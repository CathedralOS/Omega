// Combine independent register operations after inlining has exposed the halves.
// Keep each original result definition in place. Only hoist a load across
// a store when both addresses resolve to distinct local frame slots.
use super::*;

use crate::selected_rewrites::structural_rewrites::instruction_from_row;
use selected_instructions::{
    MemoryEffect, SelectedInstructionKind as Kind,
    instructions::{IntegerBinary512 as Binary, IntegerUnary512 as Unary},
};
use target::X86TargetFeature;

#[path = "halves.rs"]
mod halves;

#[derive(Clone, Copy)]
enum Operation {
    Binary(Binary),
    Unary(Unary),
    Widen,
    Quarters(Unary),
    BinaryQuarters(Binary),
}

fn operation(kind: Kind) -> Option<Operation> {
    use Operation::{Binary as Pair, Quarters, Unary as Single, Widen};
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "Only independent pure packed operations can form a wider instruction"
    )]
    Some(match kind {
        // u8x32::avg is itself two 128-bit averages.
        Kind::PackedAvgU8x16Reg => Operation::BinaryQuarters(Binary::AverageUnsignedByte),
        Kind::PackedAndNotU8x32Reg => Pair(Binary::AndNot),
        Kind::PackedAndU8x32Reg => Pair(Binary::And),
        Kind::PackedOrU8x32Reg => Pair(Binary::Or),
        Kind::PackedXorU8x32Reg => Pair(Binary::Xor),
        Kind::PackedAddI16x16Reg => Pair(Binary::AddWord),
        Kind::PackedSubI16x16Reg => Pair(Binary::SubWord),
        Kind::PackedAddI32x8Reg => Pair(Binary::AddDword),
        Kind::PackedSubI32x8Reg => Pair(Binary::SubDword),
        Kind::PackedSaturatingAddU16x16Reg => Pair(Binary::AddUnsignedWordSaturating),
        Kind::PackedSaturatingSubU16x16Reg => Pair(Binary::SubUnsignedWordSaturating),
        Kind::PackedMinU16x16Reg => Pair(Binary::MinUnsignedWord),
        Kind::PackedMaxU16x16Reg => Pair(Binary::MaxUnsignedWord),
        Kind::PackedAddI64x4Reg => Pair(Binary::AddQword),
        Kind::PackedSubI64x4Reg => Pair(Binary::SubQword),
        Kind::PackedSaturatingAddI8x32Reg => Pair(Binary::AddSignedByteSaturating),
        Kind::PackedSaturatingSubI8x32Reg => Pair(Binary::SubSignedByteSaturating),
        Kind::PackedMinI8x32Reg => Pair(Binary::MinSignedByte),
        Kind::PackedMaxI8x32Reg => Pair(Binary::MaxSignedByte),
        Kind::PackedAbsI8x32Reg => Single(Unary::AbsByte),
        Kind::PackedMulI16x16Reg => Pair(Binary::MulLowWord),
        Kind::PackedMinU8x32Reg => Pair(Binary::MinUnsignedByte),
        Kind::PackedMaxU8x32Reg => Pair(Binary::MaxUnsignedByte),
        Kind::PackedAddU8x32Reg => Pair(Binary::AddByte),
        Kind::PackedSubU8x32Reg => Pair(Binary::SubByte),
        Kind::PackedSaturatingAddU8x32Reg => Pair(Binary::AddUnsignedByteSaturating),
        Kind::PackedSaturatingSubU8x32Reg => Pair(Binary::SubUnsignedByteSaturating),
        Kind::PackedMinI16x16Reg => Pair(Binary::MinSignedWord),
        Kind::PackedMaxI16x16Reg => Pair(Binary::MaxSignedWord),
        Kind::PackedMinI32x8Reg => Pair(Binary::MinSignedDword),
        Kind::PackedMaxI32x8Reg => Pair(Binary::MaxSignedDword),
        Kind::PackedAbsI16x16Reg => Single(Unary::AbsWord),
        Kind::PackedAbsI32x8Reg => Single(Unary::AbsDword),
        Kind::PackedAbsI8x16Reg => Quarters(Unary::AbsByte),
        Kind::PackedAbsI16x8Reg => Quarters(Unary::AbsWord),
        Kind::PackedAbsI32x4Reg => Quarters(Unary::AbsDword),
        Kind::PackedShiftRightLogicalI16x8Reg { count } if count < 16 => {
            Quarters(Unary::RightWord(count))
        }
        Kind::PackedShiftLeftU32x4Reg { count } | Kind::PackedVexShiftLeftU32x4Reg { count }
            if count < 32 =>
        {
            Quarters(Unary::LeftDword(count))
        }
        Kind::PackedShiftRightArithmeticI32x4Reg { count }
        | Kind::PackedVexShiftRightArithmeticI32x4Reg { count }
            if count < 32 =>
        {
            Quarters(Unary::RightArithmeticDword(count))
        }
        Kind::PackedSllI16x16Reg { count } if count < 16 => Single(Unary::LeftWord(count)),
        Kind::PackedSrlI16x16Reg { count } if count < 16 => Single(Unary::RightWord(count)),
        Kind::PackedSraI16x16Reg { count } if count < 16 => {
            Single(Unary::RightArithmeticWord(count))
        }
        Kind::PackedSllI32x8Reg { count } if count < 32 => Single(Unary::LeftDword(count)),
        Kind::PackedSraI32x8Reg { count } if count < 32 => {
            Single(Unary::RightArithmeticDword(count))
        }
        Kind::PackedSrlI32x8Reg { count } if count < 32 => Single(Unary::RightDword(count)),
        Kind::PackedMulHighRoundScaleI16x16Reg | Kind::PackedMulHighRoundScaleI16x16RawReg => {
            Pair(Binary::MulHighRoundScaleWord)
        }
        Kind::PackedMaddI16x16ToI32x8Reg => Pair(Binary::MulAddWords),
        Kind::PackedMulAddBytesU8I8SatToI16x16Reg => Pair(Binary::MulAddBytesSaturating),
        Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg | Kind::PackedNarrowI16x16ToU8x32Reg => {
            Pair(Binary::PackUnsignedBytes)
        }
        Kind::PackedPackInLanesI32x8ToI16x16Reg | Kind::PackedPackI32x8ToI16x16Reg => {
            Pair(Binary::PackSignedWords)
        }
        Kind::PackedWidenU8x16ToI16x16Reg => Widen,
        _ => return None,
    })
}

// The portable byte average is expressed as two XMM averages per YMM.
// Follow both inputs back through matching low/high views. A pair of
// unrelated inserts (or swapped halves) is not an average of the YMMs.
fn average_inputs(rows: &[SelectedInstruction], end: usize) -> Option<[VirtualRegisterId; 2]> {
    let [left_low, right_low, third, fourth, fifth, high, join] =
        rows.get(end.checked_sub(6)?..=end)?
    else {
        return None;
    };
    let (low, left_high, right_high) = if fifth.kind == Kind::PackedAvgU8x16Reg {
        (fifth, third, fourth)
    } else if third.kind == Kind::PackedAvgU8x16Reg {
        (third, fourth, fifth)
    } else {
        return None;
    };
    if join.kind != Kind::PackedInsertHigh128Of256Reg
        || low.kind != Kind::PackedAvgU8x16Reg
        || high.kind != Kind::PackedAvgU8x16Reg
        || !join.vreg_uses().eq(low.vreg_defs().chain(high.vreg_defs()))
    {
        return None;
    }
    let mut inputs = [VirtualRegisterId(0); 2];
    let mut definitions = [VirtualRegisterId(0); 6];
    for (index, row) in rows[end - 6..end].iter().enumerate() {
        let output = row.vreg_defs().next()?;
        if definitions[..index].contains(&output) {
            return None;
        }
        definitions[index] = output;
    }
    for (index, (lower, upper)) in [(left_low, left_high), (right_low, right_high)]
        .into_iter()
        .enumerate()
    {
        let source = lower.vreg_uses().next()?;
        if lower.kind != Kind::PackedExtractLow128Of256Reg
            || upper.kind != Kind::PackedExtractHigh128Of256Reg
            || upper.vreg_uses().next()? != source
            || low.vreg_uses().nth(index)? != lower.vreg_defs().next()?
            || high.vreg_uses().nth(index)? != upper.vreg_defs().next()?
            || definitions.contains(&source)
        {
            return None;
        }
        inputs[index] = source;
    }
    Some(inputs)
}

fn candidate_at(rows: &[SelectedInstruction], position: usize) -> Option<Operation> {
    let kind = rows[position].kind;
    if kind == Kind::PackedInsertHigh128Of256Reg {
        average_inputs(rows, position)?;
        return Some(Operation::Binary(Binary::AverageUnsignedByte));
    }
    operation(kind)
}

const COMBINE_WINDOW_LEN: usize = 72;

fn local_frame_slot(rows: &[SelectedInstruction], position: usize) -> Option<LocalStorageSlotId> {
    if let Some((FrameStorageSlotId::Local(slot), _, _, _)) =
        rows[position].kind.direct_frame_access()
    {
        return Some(slot);
    }
    let pointer = rows[position].vreg_uses().next()?;
    let definition = rows[..position]
        .iter()
        .rposition(|row| row.vreg_defs().any(|register| register == pointer))?;
    let Kind::FrameAddress {
        slot: packed_slot, ..
    } = rows[definition].kind
    else {
        return None;
    };
    let FrameStorageSlotId::Local(slot) = packed_slot.expand() else {
        return None;
    };
    Some(slot)
}

fn is_hoistable_input_kind(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::PackedLoad128 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedLoad128Frame { .. }
            | Kind::PackedExtractLow128Of256Reg
            | Kind::PackedExtractHigh128Of256Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::FrameAddress { .. }
            | Kind::ImageAddress { .. }
    ) || kind.is_pure_constant_rematerialization()
}

struct InputHoistPlan {
    target: usize,
    mask: [bool; COMBINE_WINDOW_LEN],
    max_hoisted: usize,
}

/// Collect the minimal transitive closure of pure input definitions inside
/// `hoist_target..last_position` needed by `positions[1..]` so every operand of
/// the combined 512-bit operation denotes the same value before `hoist_target`.
///
/// When `positions[0]` is a 7-instruction YMM byte-average tree
/// (`PackedInsertHigh128Of256Reg`), `hoist_target` is `start - 6` so hoisted
/// loads move ahead of the entire tree without breaking its contiguity.
///
/// Fails closed if any required dependency lies inside a protected tree or
/// combined operation, carries obligations/side effects, conflicts on registers
/// (RAW/WAR/WAW) with any instruction left behind, or would move a load past a
/// potentially aliasing store, call, barrier, or trapping instruction.
fn plan_input_hoist(
    rows: &[SelectedInstruction],
    start: usize,
    positions: &[usize],
) -> Option<InputHoistPlan> {
    let target = if average_inputs(rows, start).is_some() {
        start.checked_sub(6)?
    } else {
        start
    };
    let mut mask = [false; COMBINE_WINDOW_LEN];
    let mut worklist = [0usize; COMBINE_WINDOW_LEN];
    let mut worklist_len = 0usize;
    let mut max_hoisted = 0usize;

    for &position in &positions[1..] {
        let average = average_inputs(rows, position);
        let protected_start = if average.is_some() {
            position.checked_sub(6)?
        } else {
            position
        };
        let original = rows[position].vreg_uses().filter(|_| average.is_none());
        for input in original.chain(average.into_iter().flatten()) {
            if let Some(offset) = rows[target..position]
                .iter()
                .rposition(|row| row.vreg_defs().any(|output| output == input))
            {
                let definition = target + offset;
                if definition <= start
                    || definition >= protected_start
                    || offset >= COMBINE_WINDOW_LEN
                    || positions.contains(&definition)
                {
                    return None;
                }
                if !mask[offset] {
                    mask[offset] = true;
                    worklist[worklist_len] = definition;
                    worklist_len += 1;
                    max_hoisted = max_hoisted.max(definition);
                }
            }
        }
    }

    let mut cursor = 0usize;
    while cursor < worklist_len {
        let definition = worklist[cursor];
        cursor += 1;
        let row = &rows[definition];
        let effect = row.kind.effect();
        if row.provenance.has_any_obligations()
            || !is_hoistable_input_kind(row.kind)
            || effect.may_trap
            || effect.call_or_barrier
            || effect.touches_flags
            || effect.control_flow
            || row.vreg_defs().count() != 1
        {
            return None;
        }
        for input in row.vreg_uses() {
            if let Some(offset) = rows[target..definition]
                .iter()
                .rposition(|prior| prior.vreg_defs().any(|output| output == input))
            {
                let parent = target + offset;
                if parent <= start || positions.contains(&parent) {
                    return None;
                }
                if !mask[offset] {
                    mask[offset] = true;
                    worklist[worklist_len] = parent;
                    worklist_len += 1;
                    max_hoisted = max_hoisted.max(parent);
                }
            }
        }
    }

    if max_hoisted == 0 {
        return Some(InputHoistPlan {
            target,
            mask,
            max_hoisted: 0,
        });
    }

    // Verify pairwise register and memory-ordering independence between every
    // hoisted instruction `h` and every unhoisted instruction `b` with `target <= b < h`.
    for hoisted in target + 1..=max_hoisted {
        if !mask[hoisted - target] {
            continue;
        }
        let hoisted_row = &rows[hoisted];
        let output = hoisted_row.vreg_defs().next()?;
        let is_memory_read = hoisted_row.kind.memory_effect() != MemoryEffect::None;
        let hoisted_local_slot = is_memory_read
            .then(|| local_frame_slot(rows, hoisted))
            .flatten();

        for barrier in target..hoisted {
            if mask[barrier - target] {
                continue;
            }
            let barrier_row = &rows[barrier];
            let barrier_effect = barrier_row.kind.effect();
            // Reject WAR/WAW on hoisted output and RAW/WAW on hoisted inputs.
            if barrier_row
                .operands
                .iter()
                .any(|operand| operand.virtual_register == output)
                || hoisted_row
                    .vreg_uses()
                    .any(|used| barrier_row.vreg_defs().any(|defined| defined == used))
            {
                return None;
            }
            if barrier_effect.call_or_barrier
                || barrier_effect.may_trap
                || barrier_row.provenance.has_any_obligations()
            {
                return None;
            }
            if is_memory_read && !barrier_row.kind.preserves_external_loads() {
                let disjoint_local_store = matches!(
                    barrier_row.kind,
                    Kind::PackedStore128 { .. }
                        | Kind::PackedStore256 { .. }
                        | Kind::PackedStore128Frame { .. }
                ) && hoisted_local_slot.is_some_and(|source_slot| {
                    local_frame_slot(rows, barrier)
                        .is_some_and(|dest_slot| dest_slot != source_slot)
                });
                if !disjoint_local_store {
                    return None;
                }
            }
        }
    }

    Some(InputHoistPlan {
        target,
        mask,
        max_hoisted,
    })
}

#[cfg(test)]
pub(super) fn promote(
    functions: &mut [SelectedFunction],
    contracts: &selected_instructions::SelectedProgramContracts,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Result<(), StructuralRewriteError> {
    use X86TargetFeature::{Avx512bw, Avx512f};
    let entries =
        FunctionMachineContext::entry_features(functions, Some(contracts), &[Avx512f, Avx512bw]);
    let mut ranges: Vec<_> = functions
        .iter()
        .map(|function| contracts.shared_selected_value_ranges(function.machine))
        .collect();
    promote_with_entries(
        functions,
        &entries,
        &mut MachineContexts::new(contracts, environment),
        keys,
        ranges.iter_mut(),
        &mut PromotionScratch::default(),
    )
}

#[derive(Default)]
pub(super) struct PromotionScratch {
    baseline: BaselineScratch,
    widened_stores: ScratchArena<SelectedInstructionId>,
    reconcile: cleanup::ReconcileScratch,
    compaction: selected_instructions::compaction::CompactionScratch,
}

pub(super) fn promote_with_entries<'ranges>(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    machines: &mut MachineContexts<'_>,
    keys: &SelectedConstraintKeys,
    ranges: impl ExactSizeIterator<Item = &'ranges mut Option<Arc<SelectedValueRanges>>>,
    scratch: &mut PromotionScratch,
) -> Result<(), StructuralRewriteError> {
    use X86TargetFeature::{Avx512bw, Avx512f};
    assert_eq!(functions.len(), ranges.len());
    debug_assert_eq!(functions.len(), entries.len());
    let contracts = machines.contracts();
    let environment = machines.environment();
    let widened_stores = scratch.widened_stores.reset();
    let mut run = |machines: &mut MachineContexts<'_>,
                   ranges: &mut Option<Arc<SelectedValueRanges>>,
                   (function, &entry): (&mut SelectedFunction, &target::X86FeatureSet)|
     -> Result<(), StructuralRewriteError> {
        use selected_instructions::FunctionOptFlags;
        // Wide operations can also be formed from four XMM quarters or
        // scalar byte/word copies of a 64-byte local or parameter. Neither
        // source shape requires an existing YMM or ZMM instruction.
        let flags = function.opt_flags();
        let wide = flags.contains(FunctionOptFlags::HAS_X86_WIDE);
        let packed = flags.contains(FunctionOptFlags::HAS_PACKED);
        let has_wide_storage = halves::Copies::has_wide_storage(function);
        if !wide && !packed && !has_wide_storage {
            return Ok(());
        }
        if is_checked_assembly_function(Some(contracts), function.machine) {
            return Ok(());
        }
        let Some(machine) = machines.for_feature(function, entry, Avx512f) else {
            return Ok(());
        };
        let mut next = function
            .instructions_and_terminators()
            .map(|row| row.id.0)
            .max()
            .unwrap_or(0)
            + 1;
        let mut changed = false;
        let mut folded_average = false;
        widened_stores.clear();
        let mut copies = None;
        for index in 0..function.blocks.len() {
            let block = &function.blocks[index];
            let features = machine.x86_features_at_block(block.id);
            if !features.contains(Avx512f) {
                continue;
            }
            let has_bw = features.contains(Avx512bw);
            if has_wide_storage
                && block.instructions.len() >= 32
                && !function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block.id)
                && block.instructions.iter().any(|row| {
                    matches!(
                        row.kind,
                        Kind::Load8Frame { .. }
                            | Kind::Load16Frame { .. }
                            | Kind::Load8 { .. }
                            | Kind::Load16 { .. }
                    )
                })
            {
                let copies = copies.get_or_insert_with(|| halves::Copies::new(function));
                let mut builder = Builder {
                    environment,
                    keys,
                    next: &mut next,
                    registers: &mut std::sync::Arc::make_mut(&mut function.contracts)
                        .virtual_registers,
                    prefix: Vec::new(),
                };
                changed |=
                    copies.rewrite(&mut function.blocks[index].instructions, &mut builder)?;
            }
            if !wide && !packed {
                continue;
            }
            let mut start = 0;
            while start < function.blocks[index].instructions.len() {
                let rows = &function.blocks[index].instructions;
                if rows[start].kind == Kind::PackedAvgU8x16Reg
                    && (start + 1..rows.len().min(start + 5))
                        .any(|end| average_inputs(rows, end).is_some())
                {
                    start += 1;
                    continue;
                }
                let Some(candidate) = candidate_at(rows, start) else {
                    start += 1;
                    continue;
                };
                if !has_bw
                    && !matches!(
                        candidate,
                        Operation::Binary(
                            Binary::MinSignedDword
                                | Binary::MaxSignedDword
                                | Binary::AddQword
                                | Binary::SubQword
                                | Binary::AddDword
                                | Binary::SubDword
                                | Binary::And
                                | Binary::AndNot
                                | Binary::Or
                                | Binary::Xor
                        ) | Operation::Unary(
                            Unary::AbsDword
                                | Unary::LeftDword(_)
                                | Unary::RightDword(_)
                                | Unary::RightArithmeticDword(_)
                        ) | Operation::Quarters(
                            Unary::AbsDword | Unary::LeftDword(_) | Unary::RightArithmeticDword(_),
                        )
                    )
                {
                    start += 1;
                    continue;
                }
                let count = if matches!(
                    candidate,
                    Operation::Quarters(_) | Operation::BinaryQuarters(_)
                ) {
                    4
                } else {
                    2
                };
                let mut positions = [start; 4];
                let mut found = 1;
                for position in start + 1..rows.len().min(start + 65) {
                    // A new wide temporary must never span an ABI boundary.
                    if is_call_like_inst(&rows[position].kind)
                        || rows[position].kind == Kind::VZeroUpper
                    {
                        break;
                    }
                    if rows[position].kind == rows[start].kind
                        && candidate_at(rows, position).is_some()
                    {
                        positions[found] = position;
                        found += 1;
                        if found == count {
                            break;
                        }
                    }
                }
                let positions = &positions[..count];
                if found != count {
                    start += 1;
                    continue;
                }
                // Every input must denote the same value at the first operation.
                // Hoist only pure loads/extracts/addresses across non-aliasing ops.
                let Some(hoist_plan) = plan_input_hoist(rows, start, positions) else {
                    start += 1;
                    continue;
                };
                let mut adjusted = [start; 4];
                let adjusted = &mut adjusted[..count];
                adjusted.copy_from_slice(positions);
                if hoist_plan.max_hoisted > 0 {
                    let target = hoist_plan.target;
                    let max_hoisted = hoist_plan.max_hoisted;
                    if function.boundary_settlements.iter().any(|settlement| {
                        settlement.block == function.blocks[index].id
                            && (target..=max_hoisted)
                                .contains(&(settlement.instruction_index as usize))
                    }) {
                        start += 1;
                        continue;
                    }
                    let mut write_cursor = target;
                    for offset in 1..=(max_hoisted - target) {
                        if hoist_plan.mask[offset] {
                            function.blocks[index].instructions[write_cursor..=target + offset]
                                .rotate_right(1);
                            write_cursor += 1;
                        }
                    }
                    for position in adjusted.iter_mut() {
                        if *position <= max_hoisted {
                            let moved_before = ((*position + 1)..=max_hoisted)
                                .filter(|&idx| hoist_plan.mask[idx - target])
                                .count();
                            *position += moved_before;
                        }
                    }
                    start = adjusted[0];
                }
                let mut builder = Builder {
                    environment,
                    keys,
                    next: &mut next,
                    registers: &mut std::sync::Arc::make_mut(&mut function.contracts)
                        .virtual_registers,
                    prefix: Vec::new(),
                };
                builder.combine(
                    &mut function.blocks[index].instructions,
                    adjusted,
                    candidate,
                )?;
                let added = builder.prefix.len();
                let block = &mut function.blocks[index];
                block.instructions.splice(start..start, builder.prefix);
                for settlement in
                    &mut std::sync::Arc::make_mut(&mut function.contracts).boundary_settlements
                {
                    if settlement.block == block.id && settlement.instruction_index as usize > start
                    {
                        settlement.instruction_index += added as u32;
                    }
                }
                changed = true;
                folded_average |=
                    matches!(candidate, Operation::Binary(Binary::AverageUnsignedByte));
                start += added + 1;
            }
            if let Some(store_512_key) = keys.packed_store_512
                && keys.packed_insert_high_256_of_512_reg.is_some()
                && !function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == function.blocks[index].id)
            {
                let contracts_mut = std::sync::Arc::make_mut(&mut function.contracts);
                let mut builder = Builder {
                    environment,
                    keys,
                    next: &mut next,
                    registers: &mut contracts_mut.virtual_registers,
                    prefix: Vec::new(),
                };
                if coalesce_adjacent_256_stores(
                    &mut function.blocks[index].instructions,
                    &contracts_mut.memory_accesses,
                    store_512_key,
                    &mut builder,
                    widened_stores,
                )? {
                    changed = true;
                    folded_average = true;
                }
            }
        }
        if changed {
            if let Some(copies) = copies {
                copies.remap_accesses(function);
            }
            if !widened_stores.is_empty() {
                widened_stores.sort_unstable();
                for access in &mut std::sync::Arc::make_mut(&mut function.contracts).memory_accesses
                {
                    if widened_stores.binary_search(&access.instruction).is_ok() {
                        access.byte_count = 64;
                    }
                }
            }
            if folded_average {
                scratch.baseline.run_dce(function);
            }
            if folded_average || has_wide_storage {
                // DCE can remove address materializations as well as the
                // XMM average tree. Retire their accesses before renumbering.
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    &mut scratch.reconcile,
                );
                scratch
                    .compaction
                    .prune(function, ranges.as_mut().map(Arc::make_mut));
            }
            renumber_function(function);
        }
        Ok(())
    };
    for (item, ranges) in functions.iter_mut().zip(entries.iter()).zip(ranges) {
        run(machines, ranges, item)?;
    }
    Ok(())
}

struct Builder<'a> {
    environment: &'a ValidatedTargetRegisterEnvironment,
    keys: &'a SelectedConstraintKeys,
    next: &'a mut u32,
    registers: &'a mut Vec<VirtualRegister>,
    prefix: Vec<SelectedInstruction>,
}

/// Coalesces adjacent 256-bit stores `[base + off]` and `[base + off + 32]` in
/// an AVX-512F-proven block into a single 512-bit store (`vmovdqu64`), reusing
/// the parent ZMM register directly when both halves came from
/// `PackedExtract256Of512Reg` of the same ZMM value.
fn coalesce_adjacent_256_stores(
    rows: &mut Vec<SelectedInstruction>,
    memory_accesses: &[selected_instructions::SelectedMemoryAccess],
    store_512_key: RegisterConstraintKey,
    builder: &mut Builder<'_>,
    widened_stores: &mut Vec<SelectedInstructionId>,
) -> Result<bool, StructuralRewriteError> {
    let store_512_row = constraint_row(builder.environment, store_512_key)?;
    let compatible_accesses = |lo_id: SelectedInstructionId, hi_id: SelectedInstructionId| {
        let mut lo_acc = memory_accesses
            .iter()
            .filter(|memory_access| memory_access.instruction == lo_id);
        let mut hi_acc = memory_accesses
            .iter()
            .filter(|memory_access| memory_access.instruction == hi_id);
        match (lo_acc.next(), hi_acc.next(), lo_acc.next(), hi_acc.next()) {
            (None, None, None, None) => true,
            (Some(lo), Some(hi), None, None) => {
                !is_obligation_memory_role(&lo.role)
                    && lo.role == hi.role
                    && lo.place == hi.place
                    && lo.byte_count == 32
                    && hi.byte_count == 32
                    && lo.byte_offset.checked_add(32) == Some(hi.byte_offset)
            }
            _ => false,
        }
    };
    let mut changed = false;
    let mut pos = 0usize;
    while pos + 1 < rows.len() {
        let (
            Kind::PackedStore256 {
                byte_offset: lo_off,
            },
            Kind::PackedStore256 {
                byte_offset: hi_off,
            },
        ) = (rows[pos].kind, rows[pos + 1].kind)
        else {
            pos += 1;
            continue;
        };
        if lo_off.checked_add(32) != Some(hi_off)
            || rows[pos].operands.len() != 2
            || rows[pos + 1].operands.len() != 2
            || rows[pos].operands[0].virtual_register != rows[pos + 1].operands[0].virtual_register
            || rows[pos].provenance.has_any_obligations()
            || rows[pos + 1].provenance.has_any_obligations()
            || !compatible_accesses(rows[pos].id, rows[pos + 1].id)
        {
            pos += 1;
            continue;
        }
        let base = rows[pos].operands[0].virtual_register;
        let lo_val = rows[pos].operands[1].virtual_register;
        let hi_val = rows[pos + 1].operands[1].virtual_register;
        // Check if `lo_val` and `hi_val` are direct low/high 256-bit extracts
        // of the same ZMM register with no intervening redefinition.
        let parent_zmm =
            |vreg: VirtualRegisterId, expect_high: bool| -> Option<VirtualRegisterId> {
                let def_pos = rows[..pos]
                    .iter()
                    .rposition(|row| row.vreg_defs().any(|def| def == vreg))?;
                let Kind::PackedExtract256Of512Reg {
                    high,
                    linear_pack: false,
                } = rows[def_pos].kind
                else {
                    return None;
                };
                if high != expect_high {
                    return None;
                }
                let zmm = rows[def_pos].vreg_uses().next()?;
                let redefined = rows[def_pos + 1..pos]
                    .iter()
                    .any(|row| row.vreg_defs().any(|def| def == zmm));
                (!redefined).then_some(zmm)
            };
        let wide = match (parent_zmm(lo_val, false), parent_zmm(hi_val, true)) {
            (Some(lo_zmm), Some(hi_zmm)) if lo_zmm == hi_zmm => lo_zmm,
            _ => builder.join([lo_val, hi_val])?,
        };
        let mut combined_prov = rows[pos].provenance.clone();
        let hi_prov = rows[pos + 1].provenance.clone();
        cleanup::merge_transfers(&mut combined_prov, std::iter::once(hi_prov));
        let kept_id = rows[pos].id;
        let frame_base = builder
            .keys
            .packed_store_512_frame
            .and_then(|key| constraint_row(builder.environment, key).ok())
            .filter(|row| row.operands.len() == 1)
            .and_then(|frame_row| {
                let def_pos = rows[..pos]
                    .iter()
                    .rposition(|row| row.vreg_defs().any(|def| def == base))?;
                let Kind::FrameAddress {
                    slot,
                    byte_offset: base_off,
                } = rows[def_pos].kind
                else {
                    return None;
                };
                let total_off = base_off.checked_add(lo_off)?;
                Some((frame_row, slot, total_off))
            });
        let store_512 = if let Some((frame_row, slot, total_off)) = frame_base {
            instruction_from_row(
                kept_id,
                Kind::PackedStore512Frame {
                    slot,
                    byte_offset: total_off,
                },
                &[wide],
                combined_prov,
                frame_row,
            )?
        } else {
            instruction_from_row(
                kept_id,
                Kind::PackedStore512 {
                    byte_offset: lo_off,
                },
                &[base, wide],
                combined_prov,
                store_512_row,
            )?
        };
        rows[pos] = store_512;
        rows.remove(pos + 1);
        let added = builder.prefix.len();
        if added > 0 {
            rows.splice(pos..pos, std::mem::take(&mut builder.prefix));
        }
        widened_stores.push(kept_id);
        changed = true;
        pos += added + 1;
    }
    Ok(changed)
}

impl Builder<'_> {
    fn emit(
        &mut self,
        kind: Kind,
        key: Option<RegisterConstraintKey>,
        inputs: &[VirtualRegisterId],
        bits: u16,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        let row = constraint_row(
            self.environment,
            key.ok_or_else(StructuralRewriteError::custody)?,
        )?;
        let instruction = SelectedInstructionId(*self.next);
        *self.next += 1;
        let output = VirtualRegisterId(self.registers.len() as u32);
        let operand = inputs.len();
        self.registers.push(VirtualRegister {
            id: output,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits).expect("vector width"),
            ),
            class: row.operands[operand].class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: operand as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let mut operands = inputs.to_vec();
        operands.push(output);
        self.prefix.push(instruction_from_row(
            instruction,
            kind,
            &operands,
            Default::default(),
            row,
        )?);
        Ok(output)
    }

    fn unary(
        &mut self,
        operation: Unary,
        source: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        self.emit(
            Kind::PackedIntegerUnary512 { operation },
            self.keys.packed_copy_512_reg,
            &[source],
            512,
        )
    }

    fn join(
        &mut self,
        halves: [VirtualRegisterId; 2],
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        self.emit(
            Kind::PackedInsertHigh256Of512Reg,
            self.keys.packed_insert_high_256_of_512_reg,
            &halves,
            512,
        )
    }

    fn combine(
        &mut self,
        rows: &mut [SelectedInstruction],
        positions: &[usize],
        operation: Operation,
    ) -> Result<(), StructuralRewriteError> {
        let original = rows[positions[0]].kind;
        let inputs = |operand: usize, first: usize| {
            [first, first + 1].map(|index| {
                let position = positions[index];
                if original == Kind::PackedInsertHigh128Of256Reg {
                    average_inputs(rows, position)
                        .expect("validated YMM average tree must remain intact")[operand]
                } else {
                    rows[position].operands[operand].virtual_register
                }
            })
        };
        let join_operand = |builder: &mut Self, operand| {
            if positions.len() == 2 {
                return builder.join(inputs(operand, 0));
            }
            let mut join_pair = |first| {
                builder.emit(
                    Kind::PackedInsertHigh128Of256Reg,
                    builder.keys.packed_insert_high_128_of_256_reg,
                    &inputs(operand, first),
                    256,
                )
            };
            let halves = [join_pair(0)?, join_pair(2)?];
            builder.join(halves)
        };
        let result = match operation {
            Operation::Binary(operation) | Operation::BinaryQuarters(operation) => {
                let left = join_operand(self, 0)?;
                let right = join_operand(self, 1)?;
                let product = self.emit(
                    Kind::PackedIntegerBinary512 { operation },
                    self.keys.packed_add_f32x16,
                    &[left, right],
                    512,
                )?;
                if original == Kind::PackedMulHighRoundScaleI16x16Reg {
                    // PMULHRSW wraps only MIN * MIN. abs(MIN) has its sign bit
                    // set, so subtracting that bit wraps just this result to MAX.
                    let absolute = self.unary(Unary::AbsWord, product)?;
                    let overflow = self.unary(Unary::RightWord(15), absolute)?;
                    self.emit(
                        Kind::PackedIntegerBinary512 {
                            operation: Binary::SubWord,
                        },
                        self.keys.packed_add_f32x16,
                        &[product, overflow],
                        512,
                    )?
                } else {
                    product
                }
            }
            Operation::Unary(operation) | Operation::Quarters(operation) => {
                let source = join_operand(self, 0)?;
                self.unary(operation, source)?
            }
            Operation::Widen => {
                let source = self.emit(
                    Kind::PackedInsertHigh128Of256Reg,
                    self.keys.packed_insert_high_128_of_256_reg,
                    &inputs(0, 0),
                    256,
                )?;
                self.emit(
                    Kind::PackedWidenU8x32ToI16x32Reg,
                    self.keys.packed_widen_u8x32_to_i16x32_reg,
                    &[source],
                    512,
                )?
            }
        };
        let linear_pack = matches!(
            original,
            Kind::PackedPackI32x8ToI16x16Reg | Kind::PackedNarrowI16x16ToU8x32Reg
        );
        let mut half = result;
        for (index, &position) in positions.iter().enumerate() {
            let row = &mut rows[position];
            let output = row
                .vreg_defs()
                .next()
                .ok_or_else(StructuralRewriteError::custody)?;
            let (kind, key) = if positions.len() == 4 {
                if index % 2 == 0 {
                    half = self.emit(
                        Kind::PackedExtract256Of512Reg {
                            high: index == 2,
                            linear_pack: false,
                        },
                        self.keys.packed_extract_256_of_512_reg,
                        &[result],
                        256,
                    )?;
                    (
                        Kind::PackedExtractLow128Of256Reg,
                        self.keys.packed_extract_128_of_256_reg,
                    )
                } else {
                    (
                        Kind::PackedExtractHigh128Of256Reg,
                        self.keys.packed_extract_128_of_256_reg,
                    )
                }
            } else {
                (
                    Kind::PackedExtract256Of512Reg {
                        high: index == 1,
                        linear_pack,
                    },
                    self.keys.packed_extract_256_of_512_reg,
                )
            };
            let constraint = constraint_row(
                self.environment,
                key.ok_or_else(StructuralRewriteError::custody)?,
            )?;
            *row = instruction_from_row(
                row.id,
                kind,
                &[half, output],
                row.provenance.clone(),
                constraint,
            )?;
        }
        Ok(())
    }
}
