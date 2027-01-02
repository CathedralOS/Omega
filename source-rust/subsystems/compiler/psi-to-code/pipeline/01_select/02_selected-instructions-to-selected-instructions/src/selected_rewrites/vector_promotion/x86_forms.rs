// Choose scalar bit scans and 128-bit vector forms on the final selected CFG.
// A feature probe only authorizes instructions on its proven successor paths.
#[cfg(test)]
use super::{RangeUpdate, publish_range_updates};
use super::{
    SelectedValueRanges, StructuralRewriteError, ValidatedTargetRegisterEnvironment,
    constraint_row, packed_vector_scalar_type,
};
use crate::selected_rewrites::structural_rewrites::instruction_from_row;
use selected_instruction_analyses::FunctionMachineContext;
#[cfg(test)]
use selected_instructions::SelectedInstructionPlan;

use selected_instructions::instructions::{SseIntegerOp, SseUnaryOp};
use selected_instructions::{
    MemoryFenceKind, RegisterOperation, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Kind, SelectedInstructionProvenance,
    SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction,
};
use std::sync::Arc;
use target::{Architecture, X86TargetFeature};

pub(crate) const X86_FORM_FEATURES: &[X86TargetFeature] = &[
    X86TargetFeature::Avx,
    X86TargetFeature::Bmi1,
    X86TargetFeature::Lzcnt,
    X86TargetFeature::Popcnt,
];

pub(crate) fn select_x86_forms_for_function(
    function: &mut SelectedFunction,
    entry: target::X86FeatureSet,
    environment: &ValidatedTargetRegisterEnvironment,
    machines: &mut super::MachineContexts<'_>,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> Result<bool, StructuralRewriteError> {
    if environment.target().architecture != Architecture::X86_64 {
        return Ok(false);
    }
    let mut changed = false;
    if has_x86_form_candidate(function)
        && let Some(machine) = machines.for_function(function, entry)
    {
        changed |= apply_x86_forms_to_function(function, machine, ranges, environment)?;
    }
    changed |= insert_x86_streaming_store_fences(function, ranges, environment)?;
    Ok(changed)
}

#[cfg(test)]
pub(crate) fn select_x86_forms(
    plan: &mut Arc<SelectedInstructionPlan>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<bool, StructuralRewriteError> {
    if environment.target().architecture != Architecture::X86_64 {
        return Ok(false);
    }
    let function_refs: Vec<_> = plan.functions.iter().collect();
    let has_any_candidate = function_refs
        .iter()
        .any(|function| has_x86_form_candidate(function));
    let has_any_streaming = function_refs
        .iter()
        .any(|function| has_x86_streaming_store(function));
    if !has_any_candidate && !has_any_streaming {
        return Ok(false);
    }
    let entries = if has_any_candidate {
        FunctionMachineContext::entry_features(
            &function_refs,
            Some(&plan.contracts),
            X86_FORM_FEATURES,
        )
    } else {
        vec![target::X86FeatureSet::EMPTY; function_refs.len()]
    };
    let contracts = Arc::clone(&plan.contracts);
    let check_needs_edit =
        |machines: &mut super::MachineContexts<'_>,
         (index, &entry): (usize, &target::X86FeatureSet)| {
            let function = function_refs[index];
            if super::is_checked_assembly_function(Some(&contracts), function.machine) {
                return None;
            }
            let needs_streaming = has_x86_streaming_store(function);
            let needs_forms = if has_x86_form_candidate(function)
                && let Some(machine) = machines.for_function(function, entry)
            {
                function.blocks.iter().any(|block| {
                    let features = machine.x86_features_at_block(block.id);
                    block_needs_x86_form_rewrite(
                        block,
                        features,
                        contracts.selected_value_ranges(function.machine),
                    )
                })
            } else {
                false
            };
            (needs_forms || needs_streaming).then_some((index, entry, needs_forms))
        };
    let mut machines = super::MachineContexts::new(&contracts, environment);
    let to_edit: Vec<(usize, target::X86FeatureSet, bool)> = entries
        .iter()
        .enumerate()
        .filter_map(|pair| check_needs_edit(&mut machines, pair))
        .collect();
    if to_edit.is_empty() {
        return Ok(false);
    }
    let mut machines = super::MachineContexts::new(&contracts, environment);
    let mut changed = false;
    let mut updates = Vec::new();
    for (index, entry, needs_forms) in to_edit {
        let function = &mut Arc::make_mut(plan).functions[index];
        let mut ranges = contracts.shared_selected_value_ranges(function.machine);
        let mut func_changed = false;
        if needs_forms && let Some(machine) = machines.for_function(function, entry) {
            func_changed |=
                apply_x86_forms_to_function(function, machine, &mut ranges, environment)?;
        }
        func_changed |= insert_x86_streaming_store_fences(function, &mut ranges, environment)?;
        if func_changed {
            changed = true;
            updates.extend(ranges.map(|ranges| (function.machine, ranges)));
        }
    }
    if !updates.is_empty() {
        publish_range_updates(&mut Arc::make_mut(plan).contracts, updates);
    }
    Ok(changed)
}

#[cfg(test)]
pub(crate) fn select_x86_forms_in_place(
    functions: &mut [SelectedFunction],
    contracts: &mut Arc<selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<bool, StructuralRewriteError> {
    if environment.target().architecture != Architecture::X86_64 || functions.is_empty() {
        return Ok(false);
    }
    let has_any_candidate = functions.iter().any(has_x86_form_candidate);
    let has_any_streaming = functions.iter().any(has_x86_streaming_store);
    if !has_any_candidate && !has_any_streaming {
        return Ok(false);
    }
    let entries = if has_any_candidate {
        FunctionMachineContext::entry_features(functions, Some(contracts), X86_FORM_FEATURES)
    } else {
        vec![target::X86FeatureSet::EMPTY; functions.len()]
    };
    let contracts_ref = Arc::clone(contracts);
    let run = |machines: &mut super::MachineContexts<'_>,
               (function, &entry): (&mut SelectedFunction, &target::X86FeatureSet)|
     -> Result<Option<Option<RangeUpdate>>, StructuralRewriteError> {
        if super::is_checked_assembly_function(Some(&contracts_ref), function.machine) {
            return Ok(None);
        }
        let needs_forms = has_x86_form_candidate(function);
        let needs_streaming = has_x86_streaming_store(function);
        if !needs_forms && !needs_streaming {
            return Ok(None);
        }
        let mut ranges = contracts_ref.shared_selected_value_ranges(function.machine);
        let mut func_changed = false;
        if needs_forms && let Some(machine) = machines.for_function(function, entry) {
            func_changed |=
                apply_x86_forms_to_function(function, machine, &mut ranges, environment)?;
        }
        if needs_streaming {
            func_changed |= insert_x86_streaming_store_fences(function, &mut ranges, environment)?;
        }
        if func_changed {
            Ok(Some(ranges.map(|ranges| (function.machine, ranges))))
        } else {
            Ok(None)
        }
    };
    use worker_budget::prelude::*;
    let changed: Vec<_> = functions
        .par_iter_mut()
        .zip_eq(entries.par_iter())
        .map_init(
            || super::MachineContexts::new(&contracts_ref, environment),
            run,
        )
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .flatten()
        .collect();
    let any_changed = !changed.is_empty();
    publish_range_updates(contracts, changed.into_iter().flatten());
    Ok(any_changed)
}

fn has_x86_streaming_store(function: &SelectedFunction) -> bool {
    function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::PackedStore128Streaming { .. }))
    })
}

enum StreamingFenceAction {
    SetDirty,
    AlreadyFenced,
    FenceBefore,
    Preserve,
}

fn classify_streaming_fence_instruction(kind: &Kind) -> StreamingFenceAction {
    if matches!(kind, Kind::PackedStore128Streaming { .. }) {
        return StreamingFenceAction::SetDirty;
    }
    if matches!(kind, Kind::AtomicFence | Kind::StreamingCopy) {
        return StreamingFenceAction::AlreadyFenced;
    }
    if *kind == Kind::VZeroUpper {
        return StreamingFenceAction::Preserve;
    }
    if let Kind::RegisterAccess { operation } = kind {
        return match operation {
            RegisterOperation::MemoryFence(MemoryFenceKind::Store | MemoryFenceKind::Full) => {
                StreamingFenceAction::AlreadyFenced
            }
            RegisterOperation::MemoryFence(
                MemoryFenceKind::Load
                | MemoryFenceKind::Aarch64Load
                | MemoryFenceKind::Aarch64Store
                | MemoryFenceKind::Aarch64Full,
            ) => StreamingFenceAction::FenceBefore,
            RegisterOperation::PrefetchRead { .. }
            | RegisterOperation::CpuPause
            | RegisterOperation::CpuNop
            | RegisterOperation::CpuFeatureProbe(_)
            | RegisterOperation::TimeStampCounterRead
            | RegisterOperation::SystemRead(_)
            | RegisterOperation::SegmentRead(_)
            | RegisterOperation::TaskRegisterRead => StreamingFenceAction::Preserve,
            RegisterOperation::InterruptControl(_)
            | RegisterOperation::SystemWrite(_)
            | RegisterOperation::Aarch64ReadDit
            | RegisterOperation::Aarch64EnableDit
            | RegisterOperation::Aarch64RestoreDit
            | RegisterOperation::Aarch64SpeculationBarrier
            | RegisterOperation::PrivilegeExit(_)
            | RegisterOperation::ModelSpecificRead
            | RegisterOperation::ModelSpecificWrite
            | RegisterOperation::ModelSpecificEntryWrite
            | RegisterOperation::ProcessorHalt
            | RegisterOperation::SwapGsBase
            | RegisterOperation::PortRead
            | RegisterOperation::PortWrite
            | RegisterOperation::PortRead16
            | RegisterOperation::PortWrite16
            | RegisterOperation::PortRead32
            | RegisterOperation::PortWrite32
            | RegisterOperation::GlobalDescriptorTable(_)
            | RegisterOperation::TaskRegisterActivate
            | RegisterOperation::SegmentReload(_)
            | RegisterOperation::FxState(_)
            | RegisterOperation::SoftwareInterrupt(_) => StreamingFenceAction::FenceBefore,
        };
    }
    if kind.effect().call_or_barrier {
        StreamingFenceAction::FenceBefore
    } else {
        StreamingFenceAction::Preserve
    }
}

fn terminator_requires_streaming_fence(terminator: &SelectedTerminator) -> bool {
    match terminator {
        SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::PrivilegeExit { .. } => true,
        SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::EliminateEmpty { .. } => false,
    }
}

/// Inserts hoisted x86-64 `sfence` instructions for functions containing
/// `PackedStore128Streaming`. Forward dataflow keeps non-temporal store loops
/// free of per-iteration fences and places a single `sfence` on exits, calls,
/// atomics, and hardware I/O boundaries where a prior streaming store may be live.
fn insert_x86_streaming_store_fences(
    function: &mut SelectedFunction,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<bool, StructuralRewriteError> {
    if !has_x86_streaming_store(function) {
        return Ok(false);
    }
    let fence_key = environment
        .selected_keys()
        .memory_fence
        .ok_or_else(StructuralRewriteError::custody)?;
    let fence_row = constraint_row(environment, fence_key)?;

    let block_count = function.blocks.len();
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut block_index_by_id = vec![None; max_block_id + 1];
    for (index, block) in function.blocks.iter().enumerate() {
        block_index_by_id[block.id.0 as usize] = Some(index);
    }

    let mut in_dirty = vec![false; block_count];
    let mut out_dirty = vec![false; block_count];
    loop {
        let mut changed = false;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let mut dirty = in_dirty[block_index];
            for instruction in &block.instructions {
                match classify_streaming_fence_instruction(&instruction.kind) {
                    StreamingFenceAction::SetDirty => dirty = true,
                    StreamingFenceAction::AlreadyFenced | StreamingFenceAction::FenceBefore => {
                        dirty = false;
                    }
                    StreamingFenceAction::Preserve => {}
                }
            }
            if terminator_requires_streaming_fence(&block.terminator) {
                dirty = false;
            }
            if dirty != out_dirty[block_index] {
                out_dirty[block_index] = dirty;
                changed = true;
            }
            if dirty {
                for successor_id in
                    crate::selected_rewrites::successors::terminator_successor_blocks(
                        &block.terminator,
                    )
                    .into_iter()
                    .flatten()
                {
                    if let Some(successor_index) = block_index_by_id
                        .get(successor_id.0 as usize)
                        .copied()
                        .flatten()
                        && !in_dirty[successor_index]
                    {
                        in_dirty[successor_index] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|inst| inst.id.0)
                .chain(std::iter::once(
                    terminator_instruction(&block.terminator).id.0,
                ))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let make_sfence = |id: &mut u32| {
        let instruction = SelectedInstruction {
            id: SelectedInstructionId(*id),
            kind: Kind::RegisterAccess {
                operation: RegisterOperation::MemoryFence(MemoryFenceKind::Store),
            },
            constraint: fence_key,
            operands: Default::default(),
            implicit_uses: (fence_row.implicit_uses.as_slice()).into(),
            implicit_defs: (fence_row.implicit_defs.as_slice()).into(),
            clobbers: (fence_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        *id = id.saturating_add(1);
        instruction
    };

    let (has_settlements, settled_blocks) = super::cleanup::collect_settled_blocks(function);
    let mut settlement_remaps: Vec<(selected_instructions::SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut inserted = false;

    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        let mut dirty = in_dirty[block_index];
        let track_settlement = has_settlements && settled_blocks.contains(block.id.0);
        let old_len = block.instructions.len();
        let mut pos_map = if track_settlement {
            vec![0u32; old_len + 1]
        } else {
            Vec::new()
        };
        let mut out = Vec::with_capacity(old_len + 1);
        let mut block_inserted = false;
        for (old_index, instruction) in block.instructions.drain(..).enumerate() {
            match classify_streaming_fence_instruction(&instruction.kind) {
                StreamingFenceAction::SetDirty => dirty = true,
                StreamingFenceAction::AlreadyFenced => dirty = false,
                StreamingFenceAction::FenceBefore => {
                    if dirty {
                        out.push(make_sfence(&mut next_inst_id));
                        inserted = true;
                        block_inserted = true;
                        dirty = false;
                    }
                }
                StreamingFenceAction::Preserve => {}
            }
            if track_settlement {
                pos_map[old_index] = out.len() as u32;
            }
            out.push(instruction);
        }
        if dirty && terminator_requires_streaming_fence(&block.terminator) {
            out.push(make_sfence(&mut next_inst_id));
            inserted = true;
            block_inserted = true;
        }
        if track_settlement && block_inserted {
            pos_map[old_len] = out.len() as u32;
            settlement_remaps.push((block.id, pos_map));
        }
        block.instructions = out;
    }

    if !settlement_remaps.is_empty() {
        for settlement in &mut function.boundary_settlements {
            if let Some((_, pos_map)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&new_index) = pos_map.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = new_index;
            }
        }
    }
    if inserted {
        selected_instructions::compaction::compact_with_ranges(
            function,
            ranges.as_mut().map(Arc::make_mut),
        );
    }
    Ok(inserted)
}

const UNPACK_LOW_DOUBLEWORDS_LANES: [u8; 8] = [0, 1, 8, 9, 2, 3, 10, 11];

fn is_sse2_fallback_kind(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::PackedFromGpr64Pair
            | Kind::PackedMaterializeZero
            | Kind::PackedToGpr64
            | Kind::PackedHighToGpr64
            | Kind::PackedShuffleI16x8Reg {
                lanes: UNPACK_LOW_DOUBLEWORDS_LANES
            }
    )
}

fn has_x86_form_candidate(function: &SelectedFunction) -> bool {
    function.blocks.iter().any(|block| {
        block_has_blsr_pair(block)
            || block.instructions.iter().any(|instruction| {
                is_sse2_fallback_kind(instruction.kind)
                    || matches!(
                        instruction.kind,
                        Kind::LeadingZerosU64
                            | Kind::LeadingZerosU32
                            | Kind::TrailingZerosU64
                            | Kind::TrailingZerosU32
                            | Kind::CountOnesU64
                            | Kind::CountOnesU32
                            | Kind::PackedShiftLeftUniformI16x8Reg
                            | Kind::PackedShiftLeftU32x4Reg { .. }
                            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
                    )
            })
    })
}

fn is_decrement_by_one(kind: &Kind) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over 600+ variant SelectedInstructionKind"
    )]
    match *kind {
        Kind::WrappingSubtractI64Immediate { immediate } => {
            matches!(
                immediate.into_integer_value(),
                semantic_vocabulary::IntegerValue::Signed(1)
                    | semantic_vocabulary::IntegerValue::Unsigned(1)
            )
        }
        Kind::WrappingAddI64Immediate { offset } => offset == -1,
        _ => false,
    }
}

fn match_blsr_pair(
    first: &selected_instructions::SelectedInstruction,
    second: &selected_instructions::SelectedInstruction,
) -> Option<(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId)> {
    if !is_decrement_by_one(&first.kind) || second.kind != Kind::BitwiseAndI64 {
        return None;
    }
    let [dec_src, dec_dst] = first.operands.as_slice() else {
        return None;
    };
    let [and_left, and_right, and_dst] = second.operands.as_slice() else {
        return None;
    };
    let source = dec_src.virtual_register;
    let temp = dec_dst.virtual_register;
    if source == temp {
        return None;
    }
    let matches_operands = (and_left.virtual_register == source
        && and_right.virtual_register == temp)
        || (and_left.virtual_register == temp && and_right.virtual_register == source);
    matches_operands.then_some((source, temp, and_dst.virtual_register))
}

fn block_has_blsr_pair(block: &selected_instructions::SelectedBlock) -> bool {
    block
        .instructions
        .windows(2)
        .any(|pair| match_blsr_pair(&pair[0], &pair[1]).is_some())
}

fn needs_sse2_fallback(
    block: &selected_instructions::SelectedBlock,
    features: target::X86FeatureSet,
) -> bool {
    !features.contains(X86TargetFeature::Avx)
        && block
            .instructions
            .iter()
            .any(|row| is_sse2_fallback_kind(row.kind))
}

// A block refinement applies to the single-definition source, including
// after register compaction. Check the actual scan width: a wider nonzero
// interval can still include a value with all of its low 32 bits clear.
fn scan_form(
    instruction: &selected_instructions::SelectedInstruction,
    block: selected_instructions::SelectedBlockId,
    features: target::X86FeatureSet,
    ranges: Option<&SelectedValueRanges>,
) -> Option<Kind> {
    let (feature, hardware, nonzero, width) = if instruction.kind == Kind::LeadingZerosU64 {
        (
            X86TargetFeature::Lzcnt,
            Kind::LzcntU64,
            Kind::LeadingZerosNonZeroU64,
            64,
        )
    } else if instruction.kind == Kind::LeadingZerosU32 {
        (
            X86TargetFeature::Lzcnt,
            Kind::LzcntU32,
            Kind::LeadingZerosNonZeroU32,
            32,
        )
    } else if instruction.kind == Kind::TrailingZerosU64 {
        (
            X86TargetFeature::Bmi1,
            Kind::Bmi1TrailingZerosU64,
            Kind::TrailingZerosNonZeroU64,
            64,
        )
    } else if instruction.kind == Kind::TrailingZerosU32 {
        (
            X86TargetFeature::Bmi1,
            Kind::Bmi1TrailingZerosU32,
            Kind::TrailingZerosNonZeroU32,
            32,
        )
    } else {
        return None;
    };
    if features.contains(feature) {
        return Some(hardware);
    }
    let [source, _destination] = instruction.operands.as_slice() else {
        return None;
    };
    let range = ranges?.range_at_block(source.virtual_register, block)?;
    let modulus = 1_i128 << width;
    // A closed interval excludes every multiple of 2^width iff it starts
    // between multiples and its endpoints lie in the same quotient bucket.
    (range.min <= range.max
        && range.min & (modulus - 1) != 0
        && range.min >> width == range.max >> width)
        .then_some(nonzero)
}

#[cfg(test)]
fn block_needs_x86_form_rewrite(
    block: &selected_instructions::SelectedBlock,
    features: target::X86FeatureSet,
    ranges: Option<&SelectedValueRanges>,
) -> bool {
    let use_scan = block
        .instructions
        .iter()
        .any(|instruction| scan_form(instruction, block.id, features, ranges).is_some());
    let use_popcnt = features.contains(X86TargetFeature::Popcnt)
        && block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::CountOnesU64 | Kind::CountOnesU32));
    let use_sse2 = needs_sse2_fallback(block, features);
    let use_vex_shift = features.contains(X86TargetFeature::Avx)
        && block.instructions.iter().any(|row| {
            matches!(
                row.kind,
                Kind::PackedShiftLeftUniformI16x8Reg
                    | Kind::PackedShiftLeftU32x4Reg { .. }
                    | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            )
        });
    let use_blsr = features.contains(X86TargetFeature::Bmi1) && block_has_blsr_pair(block);
    use_scan || use_blsr || use_popcnt || use_sse2 || use_vex_shift
}

fn apply_x86_forms_to_function(
    function: &mut SelectedFunction,
    machine: &FunctionMachineContext,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<bool, StructuralRewriteError> {
    let mut changed = false;
    let mut next_instruction = None;
    for block_index in 0..function.blocks.len() {
        let block = &function.blocks[block_index];
        let features = machine.x86_features_at_block(block.id);
        let block_id = block.id;
        for instruction in &mut function.blocks[block_index].instructions {
            if let Some(kind) = scan_form(instruction, block_id, features, ranges.as_deref()) {
                instruction.kind = kind;
                changed = true;
            }
        }
        let block = &function.blocks[block_index];
        let use_popcnt = features.contains(X86TargetFeature::Popcnt)
            && block.instructions.iter().any(|instruction| {
                matches!(instruction.kind, Kind::CountOnesU64 | Kind::CountOnesU32)
            });
        let use_vex_shift = features.contains(X86TargetFeature::Avx)
            && block.instructions.iter().any(|row| {
                matches!(
                    row.kind,
                    Kind::PackedShiftLeftUniformI16x8Reg
                        | Kind::PackedShiftLeftU32x4Reg { .. }
                        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
                )
            });
        let has_block_settlement = function
            .boundary_settlements
            .iter()
            .any(|successor| successor.block == block_id);
        let use_blsr = features.contains(X86TargetFeature::Bmi1)
            && !has_block_settlement
            && block_has_blsr_pair(block);
        let use_sse2 = needs_sse2_fallback(block, features);
        if !use_blsr && !use_popcnt && !use_sse2 && !use_vex_shift {
            continue;
        }
        changed = true;
        if use_vex_shift {
            for row in &mut function.blocks[block_index].instructions {
                if let Kind::PackedShiftLeftU32x4Reg { count } = row.kind {
                    row.kind = Kind::PackedVexShiftLeftU32x4Reg { count };
                } else if let Kind::PackedShiftRightArithmeticI32x4Reg { count } = row.kind {
                    row.kind = Kind::PackedVexShiftRightArithmeticI32x4Reg { count };
                } else if row.kind == Kind::PackedShiftLeftUniformI16x8Reg {
                    // Release the SSE two-address tie before register allocation.
                    let [source, count, destination] = row.operands.as_slice() else {
                        return Err(StructuralRewriteError::custody());
                    };
                    let key = environment
                        .selected_keys()
                        .packed_add_u32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?;
                    *row = instruction_from_row(
                        row.id,
                        Kind::PackedVexShiftLeftUniformI16x8Reg,
                        &[
                            source.virtual_register,
                            count.virtual_register,
                            destination.virtual_register,
                        ],
                        row.provenance.clone(),
                        constraint_row(environment, key)?,
                    )?;
                }
            }
        }
        if use_blsr {
            let key = environment.selected_keys().extend_integer_word;
            let row_constraint = constraint_row(environment, key)?;
            let vreg_count = function
                .virtual_registers
                .iter()
                .map(|vr| vr.id.0 as usize + 1)
                .max()
                .unwrap_or(0);
            let mut single_use_vreg = vec![0u32; vreg_count];
            let mut single_def_vreg = vec![0u32; vreg_count];
            let mut bump = |reg: VirtualRegisterId| {
                if let Some(slot) = single_use_vreg.get_mut(reg.0 as usize) {
                    *slot = slot.saturating_add(1);
                }
            };
            let mut bump_def = |reg: VirtualRegisterId| {
                if let Some(slot) = single_def_vreg.get_mut(reg.0 as usize) {
                    *slot = slot.saturating_add(1);
                }
            };
            for block in &function.blocks {
                for inst in &block.instructions {
                    for operand in &inst.operands {
                        if operand.access.reads() {
                            bump(operand.virtual_register);
                        }
                        if operand.access != register_model::RegisterOperandAccess::Use {
                            bump_def(operand.virtual_register);
                        }
                    }
                }
                for operand in
                    &selected_instructions::terminator_instruction(&block.terminator).operands
                {
                    if operand.access.reads() {
                        bump(operand.virtual_register);
                    }
                    if operand.access != register_model::RegisterOperandAccess::Use {
                        bump_def(operand.virtual_register);
                    }
                }
                for succ in
                    crate::selected_rewrites::successors::terminator_successors(&block.terminator)
                {
                    for binding in &succ.bindings {
                        if let selected_instructions::SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        {
                            bump(argument);
                            bump_def(parameter);
                        }
                    }
                    for binding in &succ.structural_bindings {
                        match binding.transport {
                            selected_instructions::SelectedStructuralTransport::Unused => {}
                            selected_instructions::SelectedStructuralTransport::WholeValue {
                                argument,
                                ..
                            } => bump(argument),
                            selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Register(reg),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Register(reg),
                                ..
                            } => bump(reg),
                            selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            } => {}
                        }
                    }
                }
            }
            let original = std::mem::take(&mut function.blocks[block_index].instructions);
            let mut rewritten = Vec::with_capacity(original.len());
            let mut iter = original.into_iter().peekable();
            let mut folded_any = false;
            while let Some(first) = iter.next() {
                if let Some(second) = iter.peek()
                    && let Some((source, temp, destination)) = match_blsr_pair(&first, second)
                    && single_use_vreg.get(temp.0 as usize).copied() == Some(1)
                    && single_def_vreg.get(temp.0 as usize).copied() == Some(1)
                    && !first
                        .operands
                        .iter()
                        .any(|operand| operand.fixed_view.is_some())
                    && !second
                        .operands
                        .iter()
                        .any(|operand| operand.fixed_view.is_some())
                {
                    let second = iter.next().expect("peeked");
                    rewritten.push(instruction_from_row(
                        second.id,
                        Kind::Bmi1BlsrI64,
                        &[source, destination],
                        second.provenance,
                        row_constraint,
                    )?);
                    folded_any = true;
                    continue;
                }
                rewritten.push(first);
            }
            function.blocks[block_index].instructions = rewritten;
            if folded_any {
                next_instruction = next_instruction.or(Some(0));
            }
        }
        if use_popcnt {
            let key = environment.selected_keys().extend_integer_word;
            let row_constraint = constraint_row(environment, key)?;
            for instruction in &mut function.blocks[block_index].instructions {
                let target_kind = if instruction.kind == Kind::CountOnesU64 {
                    Some(Kind::Sse42CountOnesU64)
                } else if instruction.kind == Kind::CountOnesU32 {
                    Some(Kind::Sse42CountOnesU32)
                } else {
                    None
                };
                if let Some(new_kind) = target_kind {
                    let [source, destination] = instruction.operands.as_slice() else {
                        return Err(StructuralRewriteError::custody());
                    };
                    *instruction = instruction_from_row(
                        instruction.id,
                        new_kind,
                        &[source.virtual_register, destination.virtual_register],
                        instruction.provenance.clone(),
                        row_constraint,
                    )?;
                }
            }
        }
        if use_sse2 {
            let mut needs_expansion = false;
            let float64_to_bits_key = environment.selected_keys().float64_to_bits;
            // PXOR and VPXOR share the same single-destination constraint.
            // MOVQ r64, xmm (`Float64ToBits`) and VMOVQ r64, xmm (`PackedToGpr64`)
            // share the same `[UseVec128, DefGpr]` shape.
            for row in &mut function.blocks[block_index].instructions {
                if row.kind == Kind::PackedMaterializeZero {
                    row.kind = Kind::PackedSseMaterializeZero;
                } else if row.kind == Kind::PackedToGpr64 {
                    let [source, destination] = row.operands.as_slice() else {
                        return Err(StructuralRewriteError::custody());
                    };
                    let key = float64_to_bits_key.ok_or_else(StructuralRewriteError::custody)?;
                    *row = instruction_from_row(
                        row.id,
                        Kind::Float64ToBits,
                        &[source.virtual_register, destination.virtual_register],
                        row.provenance.clone(),
                        constraint_row(environment, key)?,
                    )?;
                } else if matches!(
                    row.kind,
                    Kind::PackedFromGpr64Pair
                        | Kind::PackedHighToGpr64
                        | Kind::PackedShuffleI16x8Reg {
                            lanes: UNPACK_LOW_DOUBLEWORDS_LANES
                        }
                ) {
                    needs_expansion = true;
                }
            }
            if !needs_expansion {
                continue;
            }
            let next = next_instruction.get_or_insert_with(|| {
                function
                    .instructions_and_terminators()
                    .map(|instruction| instruction.id.0)
                    .max()
                    .unwrap_or(0)
                    + 1
            });
            expand_sse2_ops(function, block_index, next, environment)?;
        }
    }
    if next_instruction.is_some() {
        selected_instructions::compaction::compact_with_ranges(
            function,
            ranges.as_mut().map(Arc::make_mut),
        );
    }
    Ok(changed)
}

// Expand multi-instruction baseline SSE2 fallbacks so every intermediate move,
// shuffle, and register tie stays visible to allocation without fixed scratch registers.
fn expand_sse2_ops(
    function: &mut SelectedFunction,
    block_index: usize,
    next_instruction: &mut u32,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    let keys = environment.selected_keys();
    let block = &mut function.blocks[block_index];
    let contracts = Arc::make_mut(&mut function.contracts);
    let original = std::mem::take(&mut block.instructions);
    block.instructions.reserve(original.len() + 2);
    for instruction in original {
        let alloc_vector_scratch =
            |contracts: &mut selected_instructions::SelectedFunctionContracts,
             next_instruction: &mut u32,
             class: register_model::RegisterClassId,
             operand_index: u16| {
                let id = SelectedInstructionId(*next_instruction);
                *next_instruction += 1;
                let register = VirtualRegisterId(contracts.virtual_registers.len() as u32);
                contracts.virtual_registers.push(VirtualRegister {
                    id: register,
                    scalar_type: packed_vector_scalar_type(),
                    class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: id,
                        operand: operand_index,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                (id, register)
            };
        let shift_settlements =
            |contracts: &mut selected_instructions::SelectedFunctionContracts,
             block_id: selected_instructions::SelectedBlockId,
             current_len: usize,
             extra: u32| {
                for settlement in &mut contracts.boundary_settlements {
                    if settlement.block == block_id
                        && settlement.instruction_index as usize > current_len
                    {
                        settlement.instruction_index += extra;
                    }
                }
            };
        if instruction.kind == Kind::PackedFromGpr64Pair {
            let move_row = constraint_row(
                environment,
                keys.packed_from_gpr64_zero_extend
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let unpack_row = constraint_row(
                environment,
                keys.packed_binary_128_tied_left_reg
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let [low, high, destination] = instruction.operands.as_slice() else {
                return Err(StructuralRewriteError::custody());
            };
            shift_settlements(contracts, block.id, block.instructions.len(), 2);
            let (left_id, left) =
                alloc_vector_scratch(contracts, next_instruction, move_row.operands[1].class, 1);
            block.instructions.push(instruction_from_row(
                left_id,
                Kind::PackedFromGpr64ZeroExtend,
                &[low.virtual_register, left],
                Default::default(),
                move_row,
            )?);
            let (right_id, right) =
                alloc_vector_scratch(contracts, next_instruction, move_row.operands[1].class, 1);
            block.instructions.push(instruction_from_row(
                right_id,
                Kind::PackedFromGpr64ZeroExtend,
                &[high.virtual_register, right],
                Default::default(),
                move_row,
            )?);
            block.instructions.push(instruction_from_row(
                instruction.id,
                Kind::PackedSseBinary128Reg {
                    operation: SseIntegerOp::UnpackLowQuadwords,
                },
                &[left, right, destination.virtual_register],
                instruction.provenance,
                unpack_row,
            )?);
        } else if instruction.kind == Kind::PackedHighToGpr64 {
            // `pshufd swapped, src, 0x4e` moves the high 64-bit lane to the low
            // half non-destructively (baseline SSE2), then `movq dst, swapped`.
            let swap_row = constraint_row(
                environment,
                keys.packed_copy_128_reg
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let move_to_gpr_row = constraint_row(
                environment,
                keys.float64_to_bits
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let [source, destination] = instruction.operands.as_slice() else {
                return Err(StructuralRewriteError::custody());
            };
            shift_settlements(contracts, block.id, block.instructions.len(), 1);
            let (swap_id, swapped) =
                alloc_vector_scratch(contracts, next_instruction, swap_row.operands[1].class, 1);
            block.instructions.push(instruction_from_row(
                swap_id,
                Kind::PackedSseUnary128Reg {
                    operation: SseUnaryOp::SwapQuadwords,
                },
                &[source.virtual_register, swapped],
                Default::default(),
                swap_row,
            )?);
            block.instructions.push(instruction_from_row(
                instruction.id,
                Kind::Float64ToBits,
                &[swapped, destination.virtual_register],
                instruction.provenance,
                move_to_gpr_row,
            )?);
        } else if instruction.kind
            == (Kind::PackedShuffleI16x8Reg {
                lanes: UNPACK_LOW_DOUBLEWORDS_LANES,
            })
        {
            // Preserve `left` for any later uses by copying into a fresh vreg
            // before destructive SSE2 `punpckldq`.
            let copy_row = constraint_row(
                environment,
                keys.packed_copy_128_reg
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let unpack_row = constraint_row(
                environment,
                keys.packed_binary_128_tied_left_reg
                    .ok_or_else(StructuralRewriteError::custody)?,
            )?;
            let [left, right, destination] = instruction.operands.as_slice() else {
                return Err(StructuralRewriteError::custody());
            };
            shift_settlements(contracts, block.id, block.instructions.len(), 1);
            let (copy_id, copied_left) =
                alloc_vector_scratch(contracts, next_instruction, copy_row.operands[1].class, 1);
            block.instructions.push(instruction_from_row(
                copy_id,
                Kind::PackedCopy128Reg,
                &[left.virtual_register, copied_left],
                Default::default(),
                copy_row,
            )?);
            block.instructions.push(instruction_from_row(
                instruction.id,
                Kind::PackedSseBinary128Reg {
                    operation: SseIntegerOp::UnpackLowDoublewords,
                },
                &[
                    copied_left,
                    right.virtual_register,
                    destination.virtual_register,
                ],
                instruction.provenance,
                unpack_row,
            )?);
        } else {
            block.instructions.push(instruction);
        }
    }
    Ok(())
}
