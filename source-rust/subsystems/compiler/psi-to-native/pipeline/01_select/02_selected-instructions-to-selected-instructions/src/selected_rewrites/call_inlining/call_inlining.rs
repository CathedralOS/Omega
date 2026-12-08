/*
  The `SelectedAcyclicCallInlining` rewrite: bottom-up acyclic internal-call
  inlining and single-predecessor fallthrough block contraction over the
  selected functions. It runs only when the build selects it
  (`../structural_rewrites/structural_rewrites.rs`); a program lowers without it.

  It attributes all cloned callee blocks, edges, and instructions to the
  caller's own `CallSiteOwner::Operation(call_op)`, keeping Stage 15
  publication provenance intact, and maps cloned callee stack slots to
  `LocalStorageSlotId::Inlined { call_site, slot_index }`.
*/

use crate::selected_rewrites::structural_rewrites::{StructuralRewriteError, instruction_from_row};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterViewId,
};
use selected_instructions::compaction::renumber_function;
use selected_instructions::{
    FrameStorageSlotId, IeeeFloatFormat, LocalStorageSlotId, OutgoingArgumentSlotId,
    OutgoingArgumentSlotRole, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
    SelectedCallTarget, SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedOutgoingArgumentSlot, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_instruction_mut,
    terminator_successors, terminator_successors_mut,
};
use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType};
use std::collections::{BTreeSet, HashMap};
use target_vocabulary::{CallSiteOwner, NativeCallOrigin};

const MAX_INLINED_CALLEE_INSTRUCTIONS: usize = 1536;
const MAX_INLINED_CALLEE_BLOCKS: usize = 96;
const MAX_CALLER_INSTRUCTIONS_AFTER_INLINE: usize = 24576;
// Allow small leaf helpers (no remaining calls) to inline even into large
// hot callers (e.g. codec decode loops) that have already crossed the general
// caller instruction budget.
const SMALL_LEAF_CALLEE_INSTRUCTIONS: usize = 256;
const SMALL_LEAF_CALLEE_BLOCKS: usize = 24;
const MAX_CALLER_INSTRUCTIONS_AFTER_SMALL_LEAF_INLINE: usize = 32768;
// Cap inlined frame size so large-frame callees (e.g. struct zero-initializers)
// do not stack up non-overlapping `LocalStorageSlotId::Inlined` slots on 512 KiB stacks.
const MAX_INLINED_CALLEE_LOCAL_BYTES: u64 = 8192;
const MAX_CALLER_LOCAL_BYTES_AFTER_INLINE: u64 = 32768;

struct InlineEnv<'a> {
    copy_row: &'a RegisterInstructionConstraint,
    jump_row: &'a RegisterInstructionConstraint,
    copy_class: RegisterClassId,
    load64_row: Option<&'a RegisterInstructionConstraint>,
    store_row: Option<&'a RegisterInstructionConstraint>,
    frame_address_row: Option<&'a RegisterInstructionConstraint>,
    float32_to_bits_row: Option<&'a RegisterInstructionConstraint>,
    bits_to_float32_row: Option<&'a RegisterInstructionConstraint>,
    float64_to_bits_row: Option<&'a RegisterInstructionConstraint>,
    bits_to_float64_row: Option<&'a RegisterInstructionConstraint>,
}

pub(crate) fn inline_and_simplify(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    has_assembly_return: impl Fn(MachineId) -> bool,
) -> Result<(), StructuralRewriteError> {
    if functions.is_empty() {
        return Ok(());
    }
    let keys = environment.selected_keys();
    let copy_row = environment
        .constraint(keys.copy_i64)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
    let jump_row = environment
        .constraint(keys.jump)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.jump))?;
    let copy_class = validate_copy_row(copy_row, keys.copy_i64)?;
    validate_jump_row(jump_row, keys.jump)?;
    let env = InlineEnv {
        copy_row,
        jump_row,
        copy_class,
        load64_row: keys
            .load64
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_load64_row(row, copy_class)),
        store_row: keys
            .store
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_store_row(row, copy_class)),
        frame_address_row: keys
            .frame_address
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_frame_address_row(row, copy_class)),
        float32_to_bits_row: keys
            .float32_to_bits
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_to_bits_row(row, copy_class)),
        bits_to_float32_row: keys
            .bits_to_float32
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_from_bits_row(row, copy_class)),
        float64_to_bits_row: keys
            .float64_to_bits
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_to_bits_row(row, copy_class)),
        bits_to_float64_row: keys
            .bits_to_float64
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_from_bits_row(row, copy_class)),
    };

    // Inlining never changes any function's `machine`, so one index serves all lookups.
    let machines = MachineIndex::new(functions);
    let (order, in_cycle) = compute_bottom_up_order(functions, &machines);

    for caller_idx in order {
        // Skip callers with normalized foreign calls to preserve Stage 09 return-transport spans.
        if !functions[caller_idx].normalized_foreign_calls.is_empty() {
            continue;
        }
        let mut next_call_site: u32 = functions[caller_idx]
            .local_storage_slots
            .iter()
            .filter_map(|slot| match slot.id {
                LocalStorageSlotId::Inlined { call_site, .. } => call_site.checked_add(1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let mut block_idx = 0;
        while block_idx < functions[caller_idx].blocks.len() {
            let mut inlined_any = false;
            let inst_count = functions[caller_idx].blocks[block_idx].instructions.len();
            for inst_pos in 0..inst_count {
                let Some(SelectedCallTarget::Machine(callee_machine)) =
                    call_target_at(&functions[caller_idx].blocks[block_idx].instructions[inst_pos])
                else {
                    continue;
                };
                let Some(callee_idx) = machines.function(callee_machine) else {
                    continue;
                };
                // Keep callees with assembly returns un-inlined; they observe the real exit ABI.
                if callee_idx == caller_idx
                    || in_cycle[callee_idx]
                    || has_assembly_return(callee_machine)
                {
                    continue;
                }
                let (caller, callee) = borrow_caller_and_callee(functions, caller_idx, callee_idx);
                if try_inline_call_site(
                    caller,
                    callee,
                    block_idx,
                    CallSitePosition::Body(inst_pos),
                    &mut next_call_site,
                    &env,
                )? {
                    inlined_any = true;
                    break;
                }
            }
            if !inlined_any
                && let SelectedTerminator::TailCall { instruction, .. } =
                    &functions[caller_idx].blocks[block_idx].terminator
                && let SelectedInstructionKind::TailCall {
                    target: SelectedCallTarget::Machine(callee_machine),
                } = instruction.kind
                && let Some(callee_idx) = machines.function(callee_machine)
                && callee_idx != caller_idx
                && !in_cycle[callee_idx]
                && !has_assembly_return(callee_machine)
            {
                let (caller, callee) = borrow_caller_and_callee(functions, caller_idx, callee_idx);
                if try_inline_call_site(
                    caller,
                    callee,
                    block_idx,
                    CallSitePosition::TailCall,
                    &mut next_call_site,
                    &env,
                )? {
                    inlined_any = true;
                }
            }
            if !inlined_any {
                block_idx += 1;
            }
        }
        let edge_copy_rows = EdgeCopyRows {
            copy_i64_row: copy_row,
            copy_i64_class: copy_class,
            copy_128: None,
            copy_256: None,
        };
        fold_edge_transfer_chains(&mut functions[caller_idx], &edge_copy_rows)?;
        merge_single_predecessor_blocks(&mut functions[caller_idx]);
        if fold_branchless_float_minmax_diamonds(&mut functions[caller_idx], environment) {
            merge_single_predecessor_blocks(&mut functions[caller_idx]);
        }
        cancel_float_bit_roundtrips(&mut functions[caller_idx]);
        selected_instructions::compaction::prune_dead_metadata(&mut functions[caller_idx]);
        renumber_function(&mut functions[caller_idx]);
    }
    Ok(())
}

fn validate_load64_row(row: &RegisterInstructionConstraint, gp_class: RegisterClassId) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
        && row.operands[1].class == gp_class
}

fn validate_store_row(row: &RegisterInstructionConstraint, gp_class: RegisterClassId) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Use
        && row.operands[0].class == gp_class
        && row.operands[1].class == gp_class
}

fn validate_frame_address_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 1
        && row.operands[0].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
}

fn validate_to_bits_row(row: &RegisterInstructionConstraint, gp_class: RegisterClassId) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[1].class == gp_class
}

fn validate_from_bits_row(row: &RegisterInstructionConstraint, gp_class: RegisterClassId) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
}

fn float_copy_rows<'a>(
    env: &'a InlineEnv<'a>,
    scalar_type: ScalarType,
    class: RegisterClassId,
) -> Option<(
    &'a RegisterInstructionConstraint,
    &'a RegisterInstructionConstraint,
    IeeeFloatFormat,
)> {
    let format = match scalar_type {
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => IeeeFloatFormat::Binary32,
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => IeeeFloatFormat::Binary64,
        _ => return None,
    };
    let (to_bits, from_bits) = match format {
        IeeeFloatFormat::Binary32 => (env.float32_to_bits_row?, env.bits_to_float32_row?),
        IeeeFloatFormat::Binary64 => (env.float64_to_bits_row?, env.bits_to_float64_row?),
    };
    if to_bits.operands[0].class == class && from_bits.operands[1].class == class {
        Some((to_bits, from_bits, format))
    } else {
        None
    }
}

fn can_copy_value(env: &InlineEnv<'_>, scalar_type: ScalarType, class: RegisterClassId) -> bool {
    class == env.copy_class || float_copy_rows(env, scalar_type, class).is_some()
}

fn alloc_gp_scratch(
    virtual_registers: &mut Vec<VirtualRegister>,
    gp_class: RegisterClassId,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(virtual_registers.len() as u32);
    virtual_registers.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("64-bit integer type is valid"),
        ),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

#[allow(clippy::too_many_arguments)]
fn emit_value_copy(
    env: &InlineEnv<'_>,
    src: VirtualRegisterId,
    dst: VirtualRegisterId,
    scalar_type: ScalarType,
    class: RegisterClassId,
    provenance: SelectedInstructionProvenance,
    virtual_registers: &mut Vec<VirtualRegister>,
    alloc_inst_id: &mut impl FnMut() -> SelectedInstructionId,
    out: &mut Vec<SelectedInstruction>,
) -> Result<SelectedInstructionId, StructuralRewriteError> {
    if class == env.copy_class {
        let id = alloc_inst_id();
        out.push(instruction_from_row(
            id,
            SelectedInstructionKind::CopyI64,
            &[src, dst],
            provenance,
            env.copy_row,
        )?);
        return Ok(id);
    }
    let (to_bits_row, from_bits_row, format) = float_copy_rows(env, scalar_type, class)
        .ok_or_else(|| StructuralRewriteError::custody_because("unsupported value copy class"))?;
    let to_id = alloc_inst_id();
    let tmp = alloc_gp_scratch(virtual_registers, env.copy_class, to_id, 1);
    let (to_kind, from_kind) = match format {
        IeeeFloatFormat::Binary32 => (
            SelectedInstructionKind::Float32ToBits,
            SelectedInstructionKind::BitsToFloat32,
        ),
        IeeeFloatFormat::Binary64 => (
            SelectedInstructionKind::Float64ToBits,
            SelectedInstructionKind::BitsToFloat64,
        ),
    };
    out.push(instruction_from_row(
        to_id,
        to_kind,
        &[src, tmp],
        provenance.clone(),
        to_bits_row,
    )?);
    let from_id = alloc_inst_id();
    out.push(instruction_from_row(
        from_id,
        from_kind,
        &[tmp, dst],
        provenance,
        from_bits_row,
    )?);
    Ok(from_id)
}

fn validate_copy_row(
    row: &RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
) -> Result<RegisterClassId, StructuralRewriteError> {
    if row.operands.len() != 2
        || row.operands[0].access != RegisterOperandAccess::Use
        || row.operands[1].access != RegisterOperandAccess::Def
        || row.operands[0].class != row.operands[1].class
    {
        return Err(StructuralRewriteError::MissingConstraint(key));
    }
    Ok(row.operands[0].class)
}

fn validate_jump_row(
    row: &RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
) -> Result<(), StructuralRewriteError> {
    if !row.operands.is_empty() {
        return Err(StructuralRewriteError::MissingConstraint(key));
    }
    Ok(())
}

fn call_target_at(instruction: &SelectedInstruction) -> Option<SelectedCallTarget> {
    match instruction.kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target } => Some(target),
        _ => None,
    }
}

fn borrow_caller_and_callee(
    functions: &mut [SelectedFunction],
    caller_idx: usize,
    callee_idx: usize,
) -> (&mut SelectedFunction, &SelectedFunction) {
    assert_ne!(caller_idx, callee_idx);
    if caller_idx < callee_idx {
        let (left, right) = functions.split_at_mut(callee_idx);
        (&mut left[caller_idx], &right[0])
    } else {
        let (left, right) = functions.split_at_mut(caller_idx);
        (&mut right[0], &left[callee_idx])
    }
}

/// Looks up a function's index by `MachineId` via binary search (returning the first match).
struct MachineIndex(Vec<(MachineId, usize)>);

impl MachineIndex {
    fn new(functions: &[SelectedFunction]) -> Self {
        let mut positions: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(idx, function)| (function.machine, idx))
            .collect();
        positions.sort_unstable();
        Self(positions)
    }

    fn function(&self, machine: MachineId) -> Option<usize> {
        let first = self.0.partition_point(|&(entry, _)| entry < machine);
        self.0
            .get(first)
            .filter(|&&(entry, _)| entry == machine)
            .map(|&(_, idx)| idx)
    }
}

/// Orders functions bottom-up (callees before callers) via Tarjan SCCs and marks cyclic ones.
fn compute_bottom_up_order(
    functions: &[SelectedFunction],
    machines: &MachineIndex,
) -> (Vec<usize>, Vec<bool>) {
    let lookup_machine = |machine: MachineId| machines.function(machine);
    let n = functions.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_loop = vec![false; n];
    for (idx, function) in functions.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for inst in function.instructions() {
            if let Some(SelectedCallTarget::Machine(target)) = inst.kind.call_target()
                && let Some(target_idx) = lookup_machine(target)
            {
                if target_idx == idx {
                    has_self_loop[idx] = true;
                } else if seen.insert(target_idx) {
                    adj[idx].push(target_idx);
                }
            }
        }
        for block in &function.blocks {
            if let Some(SelectedCallTarget::Machine(target)) =
                terminator_instruction(&block.terminator).kind.call_target()
                && let Some(target_idx) = lookup_machine(target)
            {
                if target_idx == idx {
                    has_self_loop[idx] = true;
                } else if seen.insert(target_idx) {
                    adj[idx].push(target_idx);
                }
            }
        }
    }

    struct TarjanState<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, state: &mut TarjanState<'_>) {
        let v_idx = state.index;
        state.indices[v] = Some(v_idx);
        state.lowlink[v] = v_idx;
        state.index += 1;
        state.stack.push(v);
        state.on_stack[v] = true;

        for &w in &state.adj[v] {
            if state.indices[w].is_none() {
                strongconnect(w, state);
                state.lowlink[v] = state.lowlink[v].min(state.lowlink[w]);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(state.indices[w].unwrap());
            }
        }

        if state.lowlink[v] == v_idx {
            let mut scc = Vec::new();
            while let Some(w) = state.stack.pop() {
                state.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            state.sccs.push(scc);
        }
    }

    let mut state = TarjanState {
        adj: &adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            strongconnect(v, &mut state);
        }
    }

    // Tarjan emits SCCs in reverse topological order: callees come first.
    let mut order = Vec::with_capacity(n);
    let mut in_cycle = vec![false; n];
    for scc in state.sccs {
        let cyclic = scc.len() > 1 || (scc.len() == 1 && has_self_loop[scc[0]]);
        for v in scc {
            in_cycle[v] = cyclic;
            order.push(v);
        }
    }
    (order, in_cycle)
}

#[derive(Clone, Copy)]
struct ParamCopySpec {
    caller_arg: VirtualRegisterId,
    callee_param: VirtualRegisterId,
    new_origin: ParamOriginKind,
}

#[derive(Clone, Copy)]
enum ParamOriginKind {
    EntryParameter {
        source_value: semantic_vocabulary::ValueId,
    },
    AbiTransport {
        place: semantic_vocabulary::PlaceId,
        byte_offset: u32,
    },
}

struct MultiPredJoinSpec {
    callee_block_idx: usize,
    params: Vec<(
        VirtualRegisterId,
        LocalStorageSlotId,
        semantic_vocabulary::ValueId,
    )>,
}

struct EdgeTransferSpec {
    src_callee_block_idx: usize,
    succ_idx: usize,
    target_callee_block_idx: usize,
    is_multi_pred_target: bool,
    transfers: Vec<(VirtualRegisterId, VirtualRegisterId)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallSitePosition {
    Body(usize),
    TailCall,
}

struct InlinedPlan {
    call_op: OperationId,
    caller_src_block: BlockId,
    /// Present when inlining a `SelectedTerminator::TailCall` site: cloned callee
    /// `Return` and `TailCall` terminators stay as exits carrying this return edge
    /// rather than branching to a continuation block.
    tail_return_edge: Option<semantic_vocabulary::EdgeId>,
    slot_map: HashMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: Vec<SelectedOutgoingArgumentSlot>,
    outgoing_map: HashMap<OutgoingArgumentSlotId, LocalStorageSlotId>,
    callee_outgoing_map: HashMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
    reg_map: HashMap<VirtualRegisterId, VirtualRegisterId>,
    arg_copies: Vec<ParamCopySpec>,
    /// Copies from each callee return block's return registers into the call's result registers.
    ret_copies: HashMap<usize, Vec<(VirtualRegisterId, VirtualRegisterId)>>,
    multi_pred_joins: Vec<MultiPredJoinSpec>,
    multi_pred_param_slots: HashMap<VirtualRegisterId, LocalStorageSlotId>,
    edge_transfers: Vec<EdgeTransferSpec>,
    extra_inlined_slots: Vec<(LocalStorageSlotId, SelectedLocalStorageSlot)>,
    call_work_provenance: Option<SelectedInstructionProvenance>,
}

fn total_instructions(function: &SelectedFunction) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum()
}

fn try_inline_call_site(
    caller: &mut SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    next_call_site: &mut u32,
    env: &InlineEnv<'_>,
) -> Result<bool, StructuralRewriteError> {
    let Some(plan) =
        check_inline_eligibility(caller, callee, caller_block_idx, site, *next_call_site, env)
    else {
        return Ok(false);
    };

    *next_call_site += 1;
    apply_inline(caller, callee, caller_block_idx, site, plan, env)?;
    Ok(true)
}

fn compute_callee_cycles(
    callee: &SelectedFunction,
    index_by_id: &HashMap<SelectedBlockId, usize>,
) -> Option<(Vec<usize>, Vec<bool>)> {
    let n = callee.blocks.len();
    let mut pred_counts = vec![0usize; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self_loop = vec![false; n];
    for (src_idx, block) in callee.blocks.iter().enumerate() {
        for succ in terminator_successors(&block.terminator) {
            let &dst_idx = index_by_id.get(&succ.block)?;
            pred_counts[dst_idx] += 1;
            if dst_idx == src_idx {
                has_self_loop[src_idx] = true;
            } else if !adj[src_idx].contains(&dst_idx) {
                adj[src_idx].push(dst_idx);
            }
        }
    }

    struct TarjanState<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        in_cycle: Vec<bool>,
        has_self_loop: &'a [bool],
    }

    fn strongconnect(v: usize, state: &mut TarjanState<'_>) {
        let v_idx = state.index;
        state.indices[v] = Some(v_idx);
        state.lowlink[v] = v_idx;
        state.index += 1;
        state.stack.push(v);
        state.on_stack[v] = true;
        for &w in &state.adj[v] {
            if state.indices[w].is_none() {
                strongconnect(w, state);
                state.lowlink[v] = state.lowlink[v].min(state.lowlink[w]);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(state.indices[w].unwrap());
            }
        }
        if state.lowlink[v] == v_idx {
            let mut scc = Vec::new();
            while let Some(w) = state.stack.pop() {
                state.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            let cyclic = scc.len() > 1 || (scc.len() == 1 && state.has_self_loop[scc[0]]);
            if cyclic {
                for w in scc {
                    state.in_cycle[w] = true;
                }
            }
        }
    }

    let mut state = TarjanState {
        adj: &adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        in_cycle: vec![false; n],
        has_self_loop: &has_self_loop,
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            strongconnect(v, &mut state);
        }
    }
    Some((pred_counts, state.in_cycle))
}

fn match_incoming_slot(
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    abi_stack_byte_offset: u32,
    byte_offset: u32,
) -> Option<(&SelectedOutgoingArgumentSlot, u32)> {
    let mut matched: Option<(&SelectedOutgoingArgumentSlot, u32)> = None;
    for slot in outgoing_slots {
        if slot.id.role != OutgoingArgumentSlotRole::Argument {
            continue;
        }
        let Some(rel) = abi_stack_byte_offset.checked_sub(slot.abi_stack_byte_offset) else {
            continue;
        };
        if rel < slot.byte_size
            && rel
                .checked_add(byte_offset)
                .is_some_and(|end| end <= slot.byte_size)
        {
            if matched.is_some() {
                return None;
            }
            matched = Some((slot, rel + byte_offset));
        }
    }
    matched
}

fn check_inline_eligibility(
    caller: &SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    call_site_id: u32,
    env: &InlineEnv<'_>,
) -> Option<InlinedPlan> {
    let callee_inst_count = total_instructions(callee);
    let callee_local_bytes: u64 = callee
        .local_storage_slots
        .iter()
        .fold(0u64, |acc, s| acc.saturating_add(u64::from(s.byte_size)));
    let caller_local_bytes: u64 = caller
        .local_storage_slots
        .iter()
        .fold(0u64, |acc, s| acc.saturating_add(u64::from(s.byte_size)));
    let is_small_leaf = callee.calls.is_empty()
        && callee_inst_count <= SMALL_LEAF_CALLEE_INSTRUCTIONS
        && callee.blocks.len() <= SMALL_LEAF_CALLEE_BLOCKS;
    let caller_inst_limit = if is_small_leaf {
        MAX_CALLER_INSTRUCTIONS_AFTER_SMALL_LEAF_INLINE
    } else {
        MAX_CALLER_INSTRUCTIONS_AFTER_INLINE
    };
    if callee_inst_count > MAX_INLINED_CALLEE_INSTRUCTIONS
        || callee.blocks.len() > MAX_INLINED_CALLEE_BLOCKS
        || total_instructions(caller) + callee_inst_count > caller_inst_limit
    {
        return None;
    }
    let new_slot_budget = MAX_CALLER_LOCAL_BYTES_AFTER_INLINE
        .checked_sub(caller_local_bytes)?
        .min(MAX_INLINED_CALLEE_LOCAL_BYTES)
        .checked_sub(callee_local_bytes)?;
    if !callee.normalized_foreign_calls.is_empty() || !callee.boundary_settlements.is_empty() {
        return None;
    }

    let caller_block = &caller.blocks[caller_block_idx];
    if matches!(
        caller_block.origin,
        SelectedBlockOrigin::EdgeTransfer { .. } | SelectedBlockOrigin::CaseDispatch { .. }
    ) {
        return None;
    }
    let (call_inst, settlement_index, tail_return_edge) = match site {
        CallSitePosition::Body(call_inst_pos) => {
            if matches!(
                caller_block.terminator,
                SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
            ) {
                return None;
            }
            (
                &caller_block.instructions[call_inst_pos],
                call_inst_pos as u32,
                None,
            )
        }
        CallSitePosition::TailCall => {
            let SelectedTerminator::TailCall {
                instruction,
                psi_return_edge,
            } = &caller_block.terminator
            else {
                return None;
            };
            (
                instruction,
                caller_block.instructions.len() as u32,
                Some(*psi_return_edge),
            )
        }
    };
    if caller.boundary_settlements.iter().any(|settlement| {
        settlement.block == caller_block.id && settlement.instruction_index == settlement_index
    }) {
        return None;
    }

    let contract = caller
        .calls
        .iter()
        .find(|contract| contract.instruction == call_inst.id)?;
    // Keep provider, entry, and suspension calls un-inlined: physical evidence matches boundary
    // calls by exact call site, and inlining a suspension would erase its parent resume point.
    if !matches!(contract.call.source, NativeCallOrigin::Authored)
        || contract.call.suspension_crossing.is_some()
    {
        return None;
    }
    let CallSiteOwner::Operation(call_op) = contract.owner else {
        return None;
    };
    // Collect stack-passed outgoing arguments for this call and check all caller uses.
    let call_site = semantic_vocabulary::InvocationSite::Operation(call_op);
    // Guard against inlining a call whose `call_op` is already shared with another remaining
    // call in `caller` (e.g. cloned from a prior non-leaf inline) when either the caller call
    // site or the callee uses stack-passed outgoing slots that would alias on `call_site`.
    let shared_call_op = caller
        .calls
        .iter()
        .any(|other| other.instruction != call_inst.id && other.owner == contract.owner);
    let caller_has_site_outgoing = caller
        .outgoing_arguments
        .iter()
        .any(|slot| slot.id.invocation_site == call_site);
    if shared_call_op && (caller_has_site_outgoing || !callee.outgoing_arguments.is_empty()) {
        return None;
    }
    // Map callee's own outgoing argument slots (from at most one remaining internal call) onto
    // `call_site`, which is freed when `caller`'s outgoing slots for `call_site` are converted to
    // local inlined slots.
    let mut callee_outgoing_map: HashMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId> =
        HashMap::with_capacity(callee.outgoing_arguments.len());
    if !callee.outgoing_arguments.is_empty() {
        let first_site = callee.outgoing_arguments[0].id.invocation_site;
        for slot in &callee.outgoing_arguments {
            if slot.id.invocation_site != first_site {
                return None;
            }
            let remapped = OutgoingArgumentSlotId {
                invocation_site: call_site,
                argument_index: slot.id.argument_index,
                role: slot.id.role,
            };
            if callee_outgoing_map.insert(slot.id, remapped).is_some() {
                return None;
            }
        }
    }
    let outgoing_slots: Vec<SelectedOutgoingArgumentSlot> = caller
        .outgoing_arguments
        .iter()
        .filter(|slot| slot.id.invocation_site == call_site)
        .cloned()
        .collect();
    let mut next_slot_index: u32 = callee.local_storage_slots.len() as u32;
    let mut outgoing_map: HashMap<OutgoingArgumentSlotId, LocalStorageSlotId> =
        HashMap::with_capacity(outgoing_slots.len());
    let mut extra_inlined_slots: Vec<(LocalStorageSlotId, SelectedLocalStorageSlot)> = Vec::new();
    for slot in &outgoing_slots {
        let mapped = LocalStorageSlotId::Inlined {
            call_site: call_site_id,
            slot_index: next_slot_index,
        };
        next_slot_index = next_slot_index.checked_add(1)?;
        outgoing_map.insert(slot.id, mapped);
        extra_inlined_slots.push((
            mapped,
            SelectedLocalStorageSlot {
                id: mapped,
                byte_size: slot.byte_size,
                alignment: slot.alignment,
            },
        ));
    }
    let caller_inst_outgoing_ok = caller.blocks.iter().all(|block| {
        block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
            .all(|inst| match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Outgoing(id),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(id),
                    ..
                } if id.invocation_site == call_site => outgoing_map.contains_key(&id),
                _ => true,
            })
    });
    let caller_mem_outgoing_ok = caller
        .memory_accesses
        .iter()
        .all(|access| match access.role {
            SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot }
                if slot.invocation_site == call_site =>
            {
                outgoing_map.contains_key(&slot)
            }
            _ => true,
        });
    if !caller_inst_outgoing_ok || !caller_mem_outgoing_ok {
        return None;
    }
    // Keep calls un-inlined when a foreign call reads their scalar result via a durable home;
    // Stage 09 (`scalar_call_result_producer`) checks that `call_op` stays in `caller.calls`.
    if caller.normalized_foreign_calls.iter().any(|record| {
        record.call.scalar_arguments.iter().any(|argument| {
            matches!(
                argument.source,
                target_vocabulary::TargetUnitScalarArgumentSource::Home(home)
                    if home.defining_operation == call_op
            )
        })
    }) {
        return None;
    }

    // Carry call-site work metadata only when edges are empty and all sites belong to `call_op`.
    let call_work_provenance =
        if call_inst.provenance.work.is_empty() && call_inst.provenance.obligations.is_empty() {
            None
        } else {
            if !call_inst.provenance.edges.is_empty() {
                return None;
            }
            let candidate = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![call_op],
                    obligations: call_inst.provenance.obligations.clone(),
                    work: call_inst.provenance.work.clone(),
                    ..Default::default()
                },
            );
            if !candidate.work_settles_only_claimed_sites() {
                return None;
            }
            Some(candidate)
        };

    // Index call operands by `fixed_view`.
    let mut call_use_by_view: HashMap<RegisterViewId, &SelectedOperand> = HashMap::new();
    let mut call_defs: Vec<&SelectedOperand> = Vec::new();
    let mut seen_def_views = BTreeSet::new();
    for operand in &call_inst.operands {
        let view = operand.fixed_view?;
        match operand.access {
            RegisterOperandAccess::Use => {
                if call_use_by_view.insert(view, operand).is_some() {
                    return None;
                }
            }
            RegisterOperandAccess::Def => {
                if !seen_def_views.insert(view) {
                    return None;
                }
                call_defs.push(operand);
            }
            RegisterOperandAccess::UseDef => return None,
        }
    }

    // Callee entry block must be `Source(_)` (rewritten to `Operation` after inlining).
    let callee_entry = callee.block(callee.entry_block)?;
    if !matches!(callee_entry.origin, SelectedBlockOrigin::Source(_)) {
        return None;
    }

    // Check that all callee blocks, instructions, terminators, and edges can be inlined.
    let mut return_block_indices = Vec::new();
    let slot_map: HashMap<LocalStorageSlotId, LocalStorageSlotId> = callee
        .local_storage_slots
        .iter()
        .enumerate()
        .map(|(slot_index, slot)| {
            (
                slot.id,
                LocalStorageSlotId::Inlined {
                    call_site: call_site_id,
                    slot_index: slot_index as u32,
                },
            )
        })
        .collect();

    let callee_block_index: HashMap<SelectedBlockId, usize> = callee
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, block)| (block.id, idx))
        .collect();
    let (pred_counts, block_in_cycle) = compute_callee_cycles(callee, &callee_block_index)?;

    let mut callee_inst_ids = BTreeSet::new();
    let mut callee_body_inst_ids = BTreeSet::new();
    let mut callee_tail_call_count = 0usize;
    for (b_idx, block) in callee.blocks.iter().enumerate() {
        for inst in &block.instructions {
            if !instruction_is_inline_safe(inst, &slot_map, &outgoing_slots, &callee_outgoing_map) {
                return None;
            }
            callee_inst_ids.insert(inst.id);
            callee_body_inst_ids.insert(inst.id);
        }
        let term_inst = terminator_instruction(&block.terminator);
        if !instruction_is_inline_safe(term_inst, &slot_map, &outgoing_slots, &callee_outgoing_map)
        {
            return None;
        }
        callee_inst_ids.insert(term_inst.id);
        match &block.terminator {
            SelectedTerminator::Return { .. } => return_block_indices.push(b_idx),
            SelectedTerminator::TailCall { .. } if tail_return_edge.is_some() => {
                callee_tail_call_count += 1;
            }
            SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::OperationTrap { .. } => {}
            SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::TailCall { .. } => return None,
        }
    }
    let mut seen_callee_call_insts = BTreeSet::new();
    for callee_call in &callee.calls {
        let allowed_inst = if tail_return_edge.is_some() {
            callee_inst_ids.contains(&callee_call.instruction)
        } else {
            callee_body_inst_ids.contains(&callee_call.instruction)
        };
        if !seen_callee_call_insts.insert(callee_call.instruction)
            || !allowed_inst
            || !matches!(callee_call.call.source, NativeCallOrigin::Authored)
            || callee_call.call.suspension_crossing.is_some()
            || !matches!(
                callee_call.call.target,
                target_vocabulary::NativeCallTarget::Machine(_)
            )
            || !matches!(callee_call.owner, CallSiteOwner::Operation(_))
        {
            return None;
        }
    }
    for block in &callee.blocks {
        for inst in &block.instructions {
            if inst.kind.call_target().is_some() && !seen_callee_call_insts.contains(&inst.id) {
                return None;
            }
        }
        let term_inst = terminator_instruction(&block.terminator);
        if term_inst.kind.call_target().is_some() && !seen_callee_call_insts.contains(&term_inst.id)
        {
            return None;
        }
    }
    for access in &callee.memory_accesses {
        if !callee_inst_ids.contains(&access.instruction) {
            return None;
        }
        match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot }
                if !slot_map.contains_key(&slot) =>
            {
                return None;
            }
            SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot }
                if !callee_outgoing_map.contains_key(&slot) =>
            {
                return None;
            }
            _ => {}
        }
    }

    // Collect and validate callee BlockParameters and incoming edge transfers.
    let mut block_params: Vec<Vec<usize>> = vec![Vec::new(); callee.blocks.len()];
    for (r_idx, reg) in callee.virtual_registers.iter().enumerate() {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            let &b_idx = callee_block_index.get(&block)?;
            block_params[b_idx].push(r_idx);
        }
    }
    let mut multi_pred_joins = Vec::new();
    let mut multi_pred_param_slots = HashMap::new();
    for (b_idx, param_indices) in block_params.iter().enumerate() {
        if param_indices.is_empty() {
            continue;
        }
        if callee.blocks[b_idx].id == callee.entry_block
            || pred_counts[b_idx] == 0
            || block_in_cycle[b_idx]
        {
            return None;
        }
        if pred_counts[b_idx] > 1 {
            env.frame_address_row?;
            env.load64_row?;
            env.store_row?;
            let mut params = Vec::with_capacity(param_indices.len());
            for &r_idx in param_indices {
                let reg = &callee.virtual_registers[r_idx];
                if reg.class != env.copy_class {
                    return None;
                }
                let VirtualRegisterOrigin::BlockParameter { source_value, .. } = reg.origin else {
                    return None;
                };
                let slot_id = LocalStorageSlotId::Inlined {
                    call_site: call_site_id,
                    slot_index: next_slot_index,
                };
                next_slot_index = next_slot_index.checked_add(1)?;
                extra_inlined_slots.push((
                    slot_id,
                    SelectedLocalStorageSlot {
                        id: slot_id,
                        byte_size: 8,
                        alignment: 8,
                    },
                ));
                multi_pred_param_slots.insert(reg.id, slot_id);
                params.push((reg.id, slot_id, source_value));
            }
            multi_pred_joins.push(MultiPredJoinSpec {
                callee_block_idx: b_idx,
                params,
            });
        } else {
            for &r_idx in param_indices {
                let reg = &callee.virtual_registers[r_idx];
                if !can_copy_value(env, reg.scalar_type, reg.class) {
                    return None;
                }
            }
        }
    }

    let mut edge_transfers = Vec::new();
    for (src_b_idx, block) in callee.blocks.iter().enumerate() {
        for (succ_idx, succ) in terminator_successors(&block.terminator).iter().enumerate() {
            let &target_idx = callee_block_index.get(&succ.block)?;
            let mut transfers: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
            let mut seen_params: BTreeSet<VirtualRegisterId> = BTreeSet::new();
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if !seen_params.insert(parameter) {
                        return None;
                    }
                    transfers.push((argument, parameter));
                }
            }
            if let Some(case_edge) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Local { slot } = case_edge.source
                    && !slot_map.contains_key(&slot)
                {
                    return None;
                }
                for payload in &case_edge.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Unmaterialized { .. } => return None,
                        SelectedCasePayloadTransport::Unused => {}
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if !seen_params.insert(parameter) {
                                return None;
                            }
                            transfers.push((argument, parameter));
                        }
                    }
                }
            }
            let target_param_set: BTreeSet<VirtualRegisterId> = block_params[target_idx]
                .iter()
                .map(|&r_idx| callee.virtual_registers[r_idx].id)
                .collect();
            if seen_params.len() != target_param_set.len() {
                return None;
            }
            for &(argument, parameter) in &transfers {
                if !target_param_set.contains(&parameter) {
                    return None;
                }
                let arg_reg = callee.virtual_registers.get(argument.0 as usize)?;
                let param_reg = callee.virtual_registers.get(parameter.0 as usize)?;
                if arg_reg.class != param_reg.class
                    || !can_copy_value(env, param_reg.scalar_type, param_reg.class)
                {
                    return None;
                }
            }
            if !transfers.is_empty() {
                edge_transfers.push(EdgeTransferSpec {
                    src_callee_block_idx: src_b_idx,
                    succ_idx,
                    target_callee_block_idx: target_idx,
                    is_multi_pred_target: pred_counts[target_idx] > 1,
                    transfers,
                });
            }
        }
    }

    if tail_return_edge.is_some() {
        if (return_block_indices.is_empty() && callee_tail_call_count == 0) || !call_defs.is_empty()
        {
            return None;
        }
    } else if return_block_indices.is_empty() {
        return None;
    }
    // Match return registers by `fixed_view`; each return block copies into the call results.
    let mut ret_copies = HashMap::with_capacity(return_block_indices.len());
    if tail_return_edge.is_none() && !call_defs.is_empty() {
        for &return_block in &return_block_indices {
            let ret_inst = terminator_instruction(&callee.blocks[return_block].terminator);
            let mut ret_uses: HashMap<RegisterViewId, &SelectedOperand> = HashMap::new();
            for op in &ret_inst.operands {
                if op.access == RegisterOperandAccess::Use {
                    let view = op.fixed_view?;
                    if ret_uses.insert(view, op).is_some() {
                        return None;
                    }
                }
            }
            let mut copies = Vec::with_capacity(call_defs.len());
            for call_def in &call_defs {
                let caller_def_reg = caller
                    .virtual_registers
                    .get(call_def.virtual_register.0 as usize)?;
                if !can_copy_value(env, caller_def_reg.scalar_type, call_def.class) {
                    return None;
                }
                let view = call_def.fixed_view?;
                let ret_op = ret_uses.get(&view)?;
                if ret_op.class != call_def.class {
                    return None;
                }
                copies.push((ret_op.virtual_register, call_def.virtual_register));
            }
            ret_copies.insert(return_block, copies);
        }
    }

    // Match entry parameter registers and verify all entry-fixed registers are accounted for.
    let mut arg_copies = Vec::new();
    let mut used_param_views = BTreeSet::new();
    for reg in &callee.virtual_registers {
        if matches!(reg.origin, VirtualRegisterOrigin::ActivationOwner) {
            return None;
        }
        let is_entry_origin = matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
        );
        if reg.entry_fixed_view.is_some() || is_entry_origin {
            let view = reg.entry_fixed_view?;
            if !can_copy_value(env, reg.scalar_type, reg.class) || !used_param_views.insert(view) {
                return None;
            }
            let caller_arg_op = call_use_by_view.get(&view)?;
            if caller_arg_op.class != reg.class {
                return None;
            }
            let new_origin = match reg.origin {
                VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
                    ParamOriginKind::EntryParameter { source_value }
                }
                VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                    ParamOriginKind::AbiTransport {
                        place,
                        byte_offset: 0,
                    }
                }
                VirtualRegisterOrigin::AbiTransport {
                    place, byte_offset, ..
                } => ParamOriginKind::AbiTransport { place, byte_offset },
                _ => return None,
            };
            arg_copies.push(ParamCopySpec {
                caller_arg: caller_arg_op.virtual_register,
                callee_param: reg.id,
                new_origin,
            });
        }
    }

    if call_work_provenance.is_some()
        && arg_copies.is_empty()
        && callee.blocks.iter().all(|b| b.instructions.is_empty())
    {
        return None;
    }

    // Stack arguments and join parameters become private slots in the caller too.
    extra_inlined_slots
        .iter()
        .try_fold(new_slot_budget, |remaining, (_, slot)| {
            remaining.checked_sub(u64::from(slot.byte_size))
        })?;

    Some(InlinedPlan {
        call_op,
        caller_src_block: caller_block.source_block(),
        tail_return_edge,
        slot_map,
        outgoing_slots,
        outgoing_map,
        callee_outgoing_map,
        reg_map: HashMap::with_capacity(callee.virtual_registers.len()),
        arg_copies,
        ret_copies,
        multi_pred_joins,
        multi_pred_param_slots,
        edge_transfers,
        extra_inlined_slots,
        call_work_provenance,
    })
}

fn instruction_is_inline_safe(
    inst: &SelectedInstruction,
    slot_map: &HashMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    callee_outgoing_map: &HashMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
) -> bool {
    match inst.kind {
        SelectedInstructionKind::SaveFloatingControl { .. }
        | SelectedInstructionKind::RestoreFloatingControl { .. }
        | SelectedInstructionKind::NormalizedForeignCall { .. }
        | SelectedInstructionKind::HostedReadByte { .. }
        | SelectedInstructionKind::HostedWriteByteI32 { .. }
        // Stage 14 matches `ImageAddress` byte literals to the owning function's `row.operation`,
        // so callees referencing byte literals cannot be inlined.
        | SelectedInstructionKind::ImageAddress { .. } => false,
        SelectedInstructionKind::FrameAddress { slot, byte_offset } => match slot {
            FrameStorageSlotId::Local(local) => slot_map.contains_key(&local),
            FrameStorageSlotId::ActivationBase => true,
            FrameStorageSlotId::Incoming {
                abi_stack_byte_offset,
                ..
            } => match_incoming_slot(outgoing_slots, abi_stack_byte_offset, byte_offset).is_some(),
            FrameStorageSlotId::Outgoing(id) => callee_outgoing_map.contains_key(&id),
        },
        SelectedInstructionKind::Store64 { slot, .. } => match slot {
            FrameStorageSlotId::Local(local) => slot_map.contains_key(&local),
            FrameStorageSlotId::ActivationBase => true,
            FrameStorageSlotId::Incoming { .. } => false,
            FrameStorageSlotId::Outgoing(id) => callee_outgoing_map.contains_key(&id),
        },
        _ => true,
    }
}

fn apply_inline(
    caller: &mut SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    mut plan: InlinedPlan,
    env: &InlineEnv<'_>,
) -> Result<(), StructuralRewriteError> {
    let call_op = plan.call_op;
    let caller_src_block = plan.caller_src_block;
    let caller_block_id = caller.blocks[caller_block_idx].id;
    let tail_return_edge = plan.tail_return_edge;

    // 1. Add mapped local storage slots, outgoing-arg slots, and multi-pred join slots to caller.
    let mut new_slots: Vec<SelectedLocalStorageSlot> = callee
        .local_storage_slots
        .iter()
        .map(|slot| SelectedLocalStorageSlot {
            id: plan.slot_map[&slot.id],
            byte_size: slot.byte_size,
            alignment: slot.alignment,
        })
        .collect();
    for (_, slot) in &plan.extra_inlined_slots {
        new_slots.push(slot.clone());
    }
    caller.local_storage_slots.append(&mut new_slots);

    // 1b. Rewrite stack-passed outgoing arguments for this call site into local inlined slots.
    if !plan.outgoing_map.is_empty() {
        let call_site = semantic_vocabulary::InvocationSite::Operation(call_op);
        caller
            .outgoing_arguments
            .retain(|slot| slot.id.invocation_site != call_site);
        for block in &mut caller.blocks {
            for inst in
                block
                    .instructions
                    .iter_mut()
                    .chain(std::iter::once(terminator_instruction_mut(
                        &mut block.terminator,
                    )))
            {
                match &mut inst.kind {
                    SelectedInstructionKind::FrameAddress { slot, .. }
                    | SelectedInstructionKind::Store64 { slot, .. } => {
                        if let FrameStorageSlotId::Outgoing(out_id) = *slot
                            && let Some(&mapped) = plan.outgoing_map.get(&out_id)
                        {
                            *slot = FrameStorageSlotId::Local(mapped);
                        }
                    }
                    _ => {}
                }
            }
        }
        for access in &mut caller.memory_accesses {
            match &mut access.role {
                SelectedMemoryAccessRole::WriteOutgoing { slot } => {
                    if let Some(&mapped) = plan.outgoing_map.get(slot) {
                        access.role = SelectedMemoryAccessRole::WriteLocal { slot: mapped };
                    }
                }
                SelectedMemoryAccessRole::AddressOutgoing { slot } => {
                    if let Some(&mapped) = plan.outgoing_map.get(slot) {
                        access.role = SelectedMemoryAccessRole::AddressLocal { slot: mapped };
                    }
                }
                _ => {}
            }
        }
    }

    // 1c. Clone callee's own outgoing argument slots under the now-free `call_site`.
    for slot in &callee.outgoing_arguments {
        let mut cloned = slot.clone();
        cloned.id = plan.callee_outgoing_map[&slot.id];
        caller.outgoing_arguments.push(cloned);
    }

    // 2. Allocate fresh virtual registers for all callee registers in caller.
    let reg_base = caller.virtual_registers.len() as u32;
    let mut param_source_values: HashMap<VirtualRegisterId, semantic_vocabulary::ValueId> =
        HashMap::new();
    for (idx, reg) in callee.virtual_registers.iter().enumerate() {
        let new_id = VirtualRegisterId(reg_base + idx as u32);
        plan.reg_map.insert(reg.id, new_id);
        if let VirtualRegisterOrigin::BlockParameter { source_value, .. } = reg.origin {
            param_source_values.insert(reg.id, source_value);
        }
        let mut cloned = reg.clone();
        cloned.id = new_id;
        cloned.entry_fixed_view = None;
        caller.virtual_registers.push(cloned);
    }

    // Allocate fresh block IDs for cloned callee blocks + continuation block.
    let block_base = caller.blocks.len() as u32;
    let mut block_map: HashMap<SelectedBlockId, SelectedBlockId> =
        HashMap::with_capacity(callee.blocks.len());
    for (idx, block) in callee.blocks.iter().enumerate() {
        block_map.insert(block.id, SelectedBlockId(block_base + idx as u32));
    }
    let cont_block_id = SelectedBlockId(block_base + callee.blocks.len() as u32);
    let cloned_callee_entry = block_map[&callee.entry_block];

    // Pick next temporary instruction ID safely above any currently used ID in caller.
    let mut next_inst_id = caller
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .map_or(0, |m| m + 1);
    let mut alloc_inst_id = || {
        let id = SelectedInstructionId(next_inst_id);
        next_inst_id += 1;
        id
    };

    // 3. Split caller_block at call_inst_pos (or replace its TailCall terminator).
    let (call_inst_id, continuation) = match site {
        CallSitePosition::Body(call_inst_pos) => {
            let orig_caller_block = &mut caller.blocks[caller_block_idx];
            let mut tail_instructions = orig_caller_block.instructions.split_off(call_inst_pos);
            let orig_terminator = std::mem::replace(
                &mut orig_caller_block.terminator,
                // Placeholder; replaced right below.
                SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::Jump,
                        constraint: env.jump_row.key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: cloned_callee_entry,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            );
            let call_inst = tail_instructions.remove(0);
            (
                call_inst.id,
                Some((call_inst_pos, tail_instructions, orig_terminator)),
            )
        }
        CallSitePosition::TailCall => {
            let call_inst_id =
                terminator_instruction(&caller.blocks[caller_block_idx].terminator).id;
            (call_inst_id, None)
        }
    };

    let op_provenance = || {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![call_op],
                ..Default::default()
            },
        )
    };
    let tail_exit_provenance = |psi_return_edge: semantic_vocabulary::EdgeId| {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![call_op],
                edges: vec![psi_return_edge],
                ..Default::default()
            },
        )
    };
    let mut work_provenance = plan.call_work_provenance.take();

    // Emit parameter copies at the end of caller_block's prefix.
    let mut arg_copy_insts = Vec::with_capacity(plan.arg_copies.len() * 2);
    for arg in &plan.arg_copies {
        let dst = plan.reg_map[&arg.callee_param];
        let scalar_type = caller.virtual_registers[dst.0 as usize].scalar_type;
        let class = caller.virtual_registers[dst.0 as usize].class;
        let prov = work_provenance.take().unwrap_or_else(op_provenance);
        let def_id = emit_value_copy(
            env,
            arg.caller_arg,
            dst,
            scalar_type,
            class,
            prov,
            &mut caller.virtual_registers,
            &mut alloc_inst_id,
            &mut arg_copy_insts,
        )?;
        caller.virtual_registers[dst.0 as usize].origin = match arg.new_origin {
            ParamOriginKind::EntryParameter { source_value } => {
                VirtualRegisterOrigin::InstructionResult {
                    instruction: def_id,
                    source_value,
                }
            }
            ParamOriginKind::AbiTransport { place, byte_offset } => {
                VirtualRegisterOrigin::AbiTransport {
                    instruction: def_id,
                    place,
                    byte_offset,
                }
            }
        };
    }
    caller.blocks[caller_block_idx]
        .instructions
        .extend(arg_copy_insts);

    // Leave `work` empty on `OperationContinuation` jumps (`liveness.rs:1770`).
    let entry_jump_inst = instruction_from_row(
        alloc_inst_id(),
        SelectedInstructionKind::Jump,
        &[],
        op_provenance(),
        env.jump_row,
    )?;
    caller.blocks[caller_block_idx].terminator = SelectedTerminator::Jump {
        instruction: entry_jump_inst,
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
            psi_edge: None,
            block: cloned_callee_entry,
            source_target: caller_src_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };

    // 4. Clone and remap callee blocks + instructions + memory accesses.
    let mut inst_map: HashMap<SelectedInstructionId, SelectedInstructionId> = HashMap::new();
    let mut cloned_blocks = Vec::with_capacity(callee.blocks.len() + 1);
    let mut ret_copies = plan.ret_copies;
    let mut result_defined = false;

    for (callee_block_idx, block) in callee.blocks.iter().enumerate() {
        let new_block_id = block_map[&block.id];
        let mut instructions = Vec::with_capacity(block.instructions.len());
        for inst in &block.instructions {
            let new_id = alloc_inst_id();
            inst_map.insert(inst.id, new_id);
            let prov = work_provenance.take().unwrap_or_else(op_provenance);
            instructions.push(remap_callee_instruction(
                inst,
                new_id,
                prov,
                &plan.reg_map,
                &plan.slot_map,
                &plan.outgoing_slots,
                &plan.outgoing_map,
                &plan.callee_outgoing_map,
            ));
        }

        let old_term_id = terminator_instruction(&block.terminator).id;
        let new_terminator = match &block.terminator {
            SelectedTerminator::Return { instruction, .. } if tail_return_edge.is_some() => {
                let psi_return_edge = tail_return_edge.unwrap();
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                SelectedTerminator::Return {
                    instruction: remap_callee_instruction(
                        instruction,
                        new_term_id,
                        tail_exit_provenance(psi_return_edge),
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    ),
                    psi_return_edge,
                }
            }
            SelectedTerminator::TailCall { instruction, .. } if tail_return_edge.is_some() => {
                let psi_return_edge = tail_return_edge.unwrap();
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                SelectedTerminator::TailCall {
                    instruction: remap_callee_instruction(
                        instruction,
                        new_term_id,
                        tail_exit_provenance(psi_return_edge),
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    ),
                    psi_return_edge,
                }
            }
            SelectedTerminator::Return { .. } => {
                if let Some(copies) = ret_copies.remove(&callee_block_idx) {
                    for (callee_ret_src, caller_def_dst) in copies {
                        let mapped_src = plan.reg_map[&callee_ret_src];
                        let scalar_type =
                            caller.virtual_registers[caller_def_dst.0 as usize].scalar_type;
                        let class = caller.virtual_registers[caller_def_dst.0 as usize].class;
                        let def_id = emit_value_copy(
                            env,
                            mapped_src,
                            caller_def_dst,
                            scalar_type,
                            class,
                            op_provenance(),
                            &mut caller.virtual_registers,
                            &mut alloc_inst_id,
                            &mut instructions,
                        )?;
                        // Record the first return block's copy as the register origin.
                        if !result_defined {
                            remap_origin_instruction(
                                &mut caller.virtual_registers[caller_def_dst.0 as usize].origin,
                                def_id,
                            );
                        }
                    }
                    result_defined = true;
                }
                let ret_jump_id = alloc_inst_id();
                inst_map.insert(old_term_id, ret_jump_id);
                let ret_jump_inst = instruction_from_row(
                    ret_jump_id,
                    SelectedInstructionKind::Jump,
                    &[],
                    op_provenance(),
                    env.jump_row,
                )?;
                SelectedTerminator::Jump {
                    instruction: ret_jump_inst,
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: cont_block_id,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                }
            }
            other => {
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                let mut cloned_term = other.clone();
                {
                    let t_inst = terminator_instruction_mut(&mut cloned_term);
                    *t_inst = remap_callee_instruction(
                        t_inst,
                        new_term_id,
                        op_provenance(),
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    );
                }
                if let SelectedTerminator::OperationTrap { operation, .. } = &mut cloned_term {
                    *operation = call_op;
                }
                for succ in terminator_successors_mut(&mut cloned_term) {
                    succ.role = SelectedSuccessorRole::OperationContinuation { operation: call_op };
                    succ.psi_edge = None;
                    succ.block = block_map[&succ.block];
                    succ.source_target = caller_src_block;
                    succ.bindings.clear();
                    succ.structural_bindings.clear();
                    succ.structural_case = None;
                    succ.work.clear();
                }
                cloned_term
            }
        };

        cloned_blocks.push(SelectedBlock {
            id: new_block_id,
            origin: SelectedBlockOrigin::Operation {
                source: caller_src_block,
                operation: call_op,
            },
            instructions,
            terminator: new_terminator,
        });
    }

    // Continuation block holds caller suffix instructions + original terminator (body calls only).
    let continuation_pos =
        if let Some((call_inst_pos, tail_instructions, orig_terminator)) = continuation {
            cloned_blocks.push(SelectedBlock {
                id: cont_block_id,
                origin: SelectedBlockOrigin::Operation {
                    source: caller_src_block,
                    operation: call_op,
                },
                instructions: tail_instructions,
                terminator: orig_terminator,
            });
            Some(call_inst_pos)
        } else {
            None
        };
    caller.blocks.extend(cloned_blocks);

    // 5. Remap remaining VirtualRegister origins for cloned callee registers.
    for (idx, reg) in callee.virtual_registers.iter().enumerate() {
        let new_id = VirtualRegisterId(reg_base + idx as u32);
        let is_param_copy = plan.arg_copies.iter().any(|arg| arg.callee_param == reg.id);
        if is_param_copy {
            continue;
        }
        let target_reg = &mut caller.virtual_registers[new_id.0 as usize];
        target_reg.origin = match reg.origin {
            VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } => VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_map[&instruction],
                operand,
            },
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            } => VirtualRegisterOrigin::StructuralObservation {
                instruction: inst_map[&instruction],
                place,
                byte_offset,
            },
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction,
                source_value,
            } => VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: inst_map[&instruction],
                source_value,
            },
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register,
            } => VirtualRegisterOrigin::SpillAddress {
                instruction: inst_map[&instruction],
                register: plan.reg_map[&register],
            },
            VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            } => VirtualRegisterOrigin::AbiTransport {
                instruction: inst_map[&instruction],
                place,
                byte_offset,
            },
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                parameter_index,
            } => VirtualRegisterOrigin::BlockParameter {
                source_value,
                block: block_map[&block],
                parameter_index,
            },
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => VirtualRegisterOrigin::InstructionResult {
                instruction: inst_map[&instruction],
                source_value,
            },
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => {
                return Err(StructuralRewriteError::custody_because(
                    "unmatched callee entry parameter escaped eligibility check",
                ));
            }
        };
    }

    // 5b. Materialize callee internal BlockParameter edge transfers.
    for join in &plan.multi_pred_joins {
        let frame_address_row = env.frame_address_row.ok_or_else(|| {
            StructuralRewriteError::custody_because("missing frame_address constraint")
        })?;
        let load64_row = env
            .load64_row
            .ok_or_else(|| StructuralRewriteError::custody_because("missing load64 constraint"))?;
        let mut prefix = Vec::with_capacity(join.params.len() * 2);
        for &(callee_param, slot, source_value) in &join.params {
            let mapped_param = plan.reg_map[&callee_param];
            let fa_id = alloc_inst_id();
            let addr = alloc_gp_scratch(&mut caller.virtual_registers, env.copy_class, fa_id, 0);
            prefix.push(instruction_from_row(
                fa_id,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                &[addr],
                op_provenance(),
                frame_address_row,
            )?);
            let load_id = alloc_inst_id();
            prefix.push(instruction_from_row(
                load_id,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                &[addr, mapped_param],
                op_provenance(),
                load64_row,
            )?);
            caller.virtual_registers[mapped_param.0 as usize].origin =
                VirtualRegisterOrigin::InstructionResult {
                    instruction: load_id,
                    source_value,
                };
        }
        let cloned_join_idx = block_base as usize + join.callee_block_idx;
        let existing = std::mem::take(&mut caller.blocks[cloned_join_idx].instructions);
        prefix.extend(existing);
        caller.blocks[cloned_join_idx].instructions = prefix;
    }

    for edge in &plan.edge_transfers {
        let mut edge_insts = Vec::new();
        if edge.is_multi_pred_target {
            let frame_address_row = env.frame_address_row.ok_or_else(|| {
                StructuralRewriteError::custody_because("missing frame_address constraint")
            })?;
            let store_row = env.store_row.ok_or_else(|| {
                StructuralRewriteError::custody_because("missing store constraint")
            })?;
            for &(callee_arg, callee_param) in &edge.transfers {
                let mapped_arg = plan.reg_map[&callee_arg];
                let slot = plan.multi_pred_param_slots[&callee_param];
                let fa_id = alloc_inst_id();
                let addr =
                    alloc_gp_scratch(&mut caller.virtual_registers, env.copy_class, fa_id, 0);
                edge_insts.push(instruction_from_row(
                    fa_id,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    &[addr],
                    op_provenance(),
                    frame_address_row,
                )?);
                let store_id = alloc_inst_id();
                edge_insts.push(instruction_from_row(
                    store_id,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    &[addr, mapped_arg],
                    op_provenance(),
                    store_row,
                )?);
            }
        } else {
            // Single-predecessor BlockParameter: resolve any parallel-copy hazards, then copy.
            let dst_set: BTreeSet<VirtualRegisterId> = edge
                .transfers
                .iter()
                .map(|&(_, param)| plan.reg_map[&param])
                .collect();
            let mut resolved_srcs = Vec::with_capacity(edge.transfers.len());
            for &(callee_arg, callee_param) in &edge.transfers {
                let mapped_arg = plan.reg_map[&callee_arg];
                let mapped_param = plan.reg_map[&callee_param];
                let src = if dst_set.contains(&mapped_arg) && mapped_arg != mapped_param {
                    let scalar_type = caller.virtual_registers[mapped_param.0 as usize].scalar_type;
                    let class = caller.virtual_registers[mapped_param.0 as usize].class;
                    let temp = VirtualRegisterId(caller.virtual_registers.len() as u32);
                    caller.virtual_registers.push(VirtualRegister {
                        id: temp,
                        scalar_type,
                        class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    let def_id = emit_value_copy(
                        env,
                        mapped_arg,
                        temp,
                        scalar_type,
                        class,
                        op_provenance(),
                        &mut caller.virtual_registers,
                        &mut alloc_inst_id,
                        &mut edge_insts,
                    )?;
                    caller.virtual_registers[temp.0 as usize].origin =
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: def_id,
                            operand: 1,
                        };
                    temp
                } else {
                    mapped_arg
                };
                resolved_srcs.push((src, callee_param, mapped_param));
            }
            for (src, callee_param, mapped_param) in resolved_srcs {
                let scalar_type = caller.virtual_registers[mapped_param.0 as usize].scalar_type;
                let class = caller.virtual_registers[mapped_param.0 as usize].class;
                let source_value = param_source_values[&callee_param];
                let def_id = emit_value_copy(
                    env,
                    src,
                    mapped_param,
                    scalar_type,
                    class,
                    op_provenance(),
                    &mut caller.virtual_registers,
                    &mut alloc_inst_id,
                    &mut edge_insts,
                )?;
                caller.virtual_registers[mapped_param.0 as usize].origin =
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: def_id,
                        source_value,
                    };
            }
        }

        let pred_block_idx = block_base as usize + edge.src_callee_block_idx;
        if matches!(
            caller.blocks[pred_block_idx].terminator,
            SelectedTerminator::Jump { .. }
        ) {
            caller.blocks[pred_block_idx]
                .instructions
                .extend(edge_insts);
        } else {
            let bridge_id = SelectedBlockId(caller.blocks.len() as u32);
            let target_id = block_map[&callee.blocks[edge.target_callee_block_idx].id];
            let bridge_jump = instruction_from_row(
                alloc_inst_id(),
                SelectedInstructionKind::Jump,
                &[],
                op_provenance(),
                env.jump_row,
            )?;
            caller.blocks.push(SelectedBlock {
                id: bridge_id,
                origin: SelectedBlockOrigin::Operation {
                    source: caller_src_block,
                    operation: call_op,
                },
                instructions: edge_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: bridge_jump,
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: target_id,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            });
            terminator_successors_mut(&mut caller.blocks[pred_block_idx].terminator)
                [edge.succ_idx]
                .block = bridge_id;
        }
    }

    // 6. Update caller calls, memory accesses, and boundary settlements.
    caller.calls.retain(|c| c.instruction != call_inst_id);
    for callee_call in &callee.calls {
        let mut cloned = callee_call.clone();
        cloned.instruction = inst_map[&callee_call.instruction];
        cloned.owner = CallSiteOwner::Operation(call_op);
        cloned.inlined_from_callee = true;
        caller.calls.push(cloned);
    }
    caller
        .memory_accesses
        .retain(|m| m.instruction != call_inst_id);
    for access in &callee.memory_accesses {
        let mut cloned = access.clone();
        cloned.instruction = inst_map[&access.instruction];
        cloned.origin = SelectedMemoryAccessOrigin::Operation(call_op);
        match &mut cloned.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } => {
                *slot = plan.slot_map[slot];
            }
            SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot } => {
                *slot = plan.callee_outgoing_map[slot];
            }
            _ => {}
        }
        caller.memory_accesses.push(cloned);
    }
    if let Some(call_inst_pos) = continuation_pos {
        for settlement in &mut caller.boundary_settlements {
            if settlement.block == caller_block_id
                && settlement.instruction_index > call_inst_pos as u32
            {
                settlement.block = cont_block_id;
                settlement.instruction_index -= call_inst_pos as u32 + 1;
            }
        }
    }

    Ok(())
}

fn remap_origin_instruction(origin: &mut VirtualRegisterOrigin, new_inst: SelectedInstructionId) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            *instruction = new_inst;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn remap_callee_instruction(
    inst: &SelectedInstruction,
    new_id: SelectedInstructionId,
    provenance: SelectedInstructionProvenance,
    reg_map: &HashMap<VirtualRegisterId, VirtualRegisterId>,
    slot_map: &HashMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    outgoing_map: &HashMap<OutgoingArgumentSlotId, LocalStorageSlotId>,
    callee_outgoing_map: &HashMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
) -> SelectedInstruction {
    let mut cloned = inst.clone();
    cloned.id = new_id;
    cloned.provenance = provenance;
    for op in &mut cloned.operands {
        op.virtual_register = reg_map[&op.virtual_register];
    }
    match &mut cloned.kind {
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(local),
            ..
        }
        | SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(local),
            ..
        } => {
            *local = slot_map[local];
        }
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Outgoing(out_id),
            ..
        }
        | SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Outgoing(out_id),
            ..
        } => {
            *out_id = callee_outgoing_map[out_id];
        }
        SelectedInstructionKind::FrameAddress { slot, byte_offset } => {
            if let FrameStorageSlotId::Incoming {
                abi_stack_byte_offset,
                ..
            } = *slot
                && let Some((matched, new_offset)) =
                    match_incoming_slot(outgoing_slots, abi_stack_byte_offset, *byte_offset)
            {
                *slot = FrameStorageSlotId::Local(outgoing_map[&matched.id]);
                *byte_offset = new_offset;
            }
        }
        _ => {}
    }
    cloned
}

fn merge_provenance_and_work(
    dst: &mut SelectedInstructionProvenance,
    src: selected_instructions::SelectedInstructionProvenanceData,
    edge_work: Vec<operation_evidence::provenance::WorkSettlement>,
) {
    if src.is_empty() && edge_work.is_empty() {
        return;
    }
    // Prepend absorbed predecessor operations ahead of `dst`'s own operations so
    // `dst.operations.last()` stays the instruction's owning operation (required
    // by Stage 14 text placement for `TailCall` `CallSiteOwner::Operation` and
    // matching `vector_promotion::cleanup::merge_provenance_into`).
    let mut prefix_ops = Vec::new();
    for op in src.operations {
        if !dst.operations.contains(&op) && !prefix_ops.contains(&op) {
            prefix_ops.push(op);
        }
    }
    for val in src.values {
        if !dst.values.contains(&val) {
            dst.values.push(val);
        }
    }
    for obl in src.obligations {
        if !dst.obligations.contains(&obl) {
            dst.obligations.push(obl);
        }
    }
    let mut edges_changed = !src.edges.is_empty();
    dst.edges.extend(src.edges);
    for w in src.work.into_iter().chain(edge_work) {
        if w.units == 0 {
            continue;
        }
        match w.site {
            operation_evidence::provenance::PsiProvenance::Operation(op) => {
                if !dst.operations.contains(&op) && !prefix_ops.contains(&op) {
                    prefix_ops.push(op);
                }
            }
            operation_evidence::provenance::PsiProvenance::Edge(edge) => {
                if !dst.edges.contains(&edge) {
                    dst.edges.push(edge);
                    edges_changed = true;
                }
            }
        }
        if let Some(existing) = dst.work.iter_mut().find(|item| item.site == w.site) {
            existing.units = existing.units.saturating_add(w.units);
        } else {
            dst.work.push(w);
        }
    }
    if !prefix_ops.is_empty() {
        prefix_ops.extend(std::mem::take(&mut dst.operations));
        dst.operations = prefix_ops;
    }
    if edges_changed {
        dst.edges.sort();
        dst.edges.dedup();
    }
}

pub(crate) struct EdgeCopyRows<'a> {
    pub(crate) copy_i64_row: &'a RegisterInstructionConstraint,
    pub(crate) copy_i64_class: RegisterClassId,
    pub(crate) copy_128: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
    pub(crate) copy_256: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
}

/// Folds `A -> E -> B` into `A` when `A` jumps unconditionally to edge-transfer block `E`,
/// `E` has single predecessor `A`, and `B` is entered only from `E`. Turns `B`'s block
/// parameters into explicit copies (usually coalesced during allocation) and moves edge work
/// onto those copies. Also bypasses `E` directly to `B` when `B` has multiple predecessors
/// and `E` holds only register bindings with no instructions or work.
pub(crate) fn fold_edge_transfer_chains(
    function: &mut SelectedFunction,
    copy_rows: &EdgeCopyRows<'_>,
) -> Result<(), StructuralRewriteError> {
    loop {
        let index_by_id: HashMap<SelectedBlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut pred_counts = vec![0usize; function.blocks.len()];
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(&succ.block) {
                    pred_counts[dst] += 1;
                }
            }
        }
        enum Action {
            FoldIntoA(usize, usize, usize),
            BypassEdgeTransfer(usize, usize),
        }
        let mut action = None;
        for (a_idx, a) in function.blocks.iter().enumerate() {
            if matches!(
                a.origin,
                SelectedBlockOrigin::EdgeTransfer { .. } | SelectedBlockOrigin::CaseDispatch { .. }
            ) {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: a_jump,
                successor: a_succ,
            } = &a.terminator
            else {
                continue;
            };
            // The jump to `E` only names bindings; `E`'s successor carries their registers.
            if !a_jump.provenance.work.is_empty()
                || a_succ.bindings.iter().any(|binding| {
                    binding.transport != selected_instructions::SelectedValueTransport::Unused
                })
                || !a_succ.structural_bindings.is_empty()
                || a_succ.structural_case.is_some()
            {
                continue;
            }
            let Some(&e_idx) = index_by_id.get(&a_succ.block) else {
                continue;
            };
            let e = &function.blocks[e_idx];
            if e_idx == a_idx
                || pred_counts[e_idx] != 1
                || !matches!(e.origin, SelectedBlockOrigin::EdgeTransfer { .. })
            {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: e_jump,
                successor: e_succ,
            } = &e.terminator
            else {
                continue;
            };
            if !e_succ.structural_bindings.is_empty() || e_succ.structural_case.is_some() {
                continue;
            }
            let Some(&b_idx) = index_by_id.get(&e_succ.block) else {
                continue;
            };
            let b = &function.blocks[b_idx];
            if b_idx != e_idx
                && e.instructions.is_empty()
                && e_succ.work.is_empty()
                && e_jump.provenance.obligations.is_empty()
                && matches!(b.origin, SelectedBlockOrigin::Source(_))
                && e_succ.bindings.iter().all(|binding| {
                    matches!(
                        binding.transport,
                        selected_instructions::SelectedValueTransport::Registers { .. }
                            | selected_instructions::SelectedValueTransport::Unused
                    )
                })
            {
                action = Some(Action::BypassEdgeTransfer(a_idx, e_idx));
                break;
            }
            let has_register_binding = e_succ.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { .. }
                )
            });
            // Edge work attaches to the first parameter copy, so work needs at least one binding.
            if !e_jump.provenance.work.is_empty()
                || !e_jump.provenance.obligations.is_empty()
                || (!e_jump.provenance.edges.is_empty()
                    && !has_register_binding
                    && !matches!(b.terminator, SelectedTerminator::Jump { .. }))
                || (!a_succ.work.is_empty() && !has_register_binding)
                || !e_succ
                    .bindings
                    .iter()
                    .all(|binding| match binding.transport {
                        selected_instructions::SelectedValueTransport::Registers {
                            parameter,
                            ..
                        } => {
                            let class = function.virtual_registers[parameter.0 as usize].class;
                            class == copy_rows.copy_i64_class
                                || copy_rows
                                    .copy_128
                                    .is_some_and(|(_, _, vec_class)| class == vec_class)
                                || copy_rows
                                    .copy_256
                                    .is_some_and(|(_, _, vec_class)| class == vec_class)
                        }
                        selected_instructions::SelectedValueTransport::Unused => true,
                    })
            {
                continue;
            }
            if b_idx == a_idx
                || b_idx == e_idx
                || b.id == function.entry_block
                || pred_counts[b_idx] != 1
                || !matches!(
                    b.origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                )
                || matches!(
                    b.terminator,
                    SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                )
                // Keep `OperationContinuation` edges in the same source block that owns them.
                || (b.source_block() != a.source_block()
                    && terminator_successors(&b.terminator).iter().any(|next| {
                        matches!(next.role, SelectedSuccessorRole::OperationContinuation { .. })
                    }))
            {
                continue;
            }
            // Require the edge to bind every parameter of `B`.
            let bound: BTreeSet<VirtualRegisterId> = e_succ
                .bindings
                .iter()
                .filter_map(|binding| match binding.transport {
                    selected_instructions::SelectedValueTransport::Registers {
                        parameter, ..
                    } => Some(parameter),
                    selected_instructions::SelectedValueTransport::Unused => None,
                })
                .collect();
            if function.virtual_registers.iter().enumerate().any(|(index, reg)| {
                matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { block, .. } if block == b.id)
                    && !bound.contains(&VirtualRegisterId(index as u32))
            }) {
                continue;
            }
            action = Some(Action::FoldIntoA(a_idx, e_idx, b_idx));
            break;
        }
        let Some(action) = action else {
            return Ok(());
        };
        if let Action::BypassEdgeTransfer(a_idx, e_idx) = action {
            let e_id = function.blocks[e_idx].id;
            let e_provenance = match &function.blocks[e_idx].terminator {
                SelectedTerminator::Jump { instruction, .. } => {
                    instruction.provenance.clone().into_data()
                }
                _ => unreachable!("checked above"),
            };
            let mut new_succ = match &function.blocks[e_idx].terminator {
                SelectedTerminator::Jump { successor, .. } => successor.clone(),
                _ => unreachable!("checked above"),
            };
            new_succ.role = SelectedSuccessorRole::Semantic;
            if let SelectedTerminator::Jump {
                instruction,
                successor,
            } = &mut function.blocks[a_idx].terminator
            {
                let a_work = std::mem::take(&mut successor.work);
                merge_provenance_and_work(&mut instruction.provenance, e_provenance, a_work);
                *successor = new_succ;
            }
            let removed: Vec<bool> = function
                .blocks
                .iter()
                .map(|block| block.id == e_id)
                .collect();
            remove_blocks(&mut function.blocks, &removed);
            continue;
        }
        let Action::FoldIntoA(a_idx, e_idx, b_idx) = action else {
            unreachable!()
        };
        let first_id = function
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
            + 1;
        let a_id = function.blocks[a_idx].id;
        let b_id = function.blocks[b_idx].id;
        let e_id = function.blocks[e_idx].id;
        let (a_edge, a_work) = match &function.blocks[a_idx].terminator {
            SelectedTerminator::Jump { successor, .. } => {
                (successor.psi_edge, successor.work.clone())
            }
            _ => unreachable!("checked above"),
        };
        let (e_edge, bindings) = match &function.blocks[e_idx].terminator {
            SelectedTerminator::Jump { successor, .. } => {
                (successor.psi_edge, successor.bindings.clone())
            }
            _ => unreachable!("checked above"),
        };
        let e_provenance = match &function.blocks[e_idx].terminator {
            SelectedTerminator::Jump { instruction, .. } => {
                instruction.provenance.clone().into_data()
            }
            _ => unreachable!("checked above"),
        };
        let e_instructions = std::mem::take(&mut function.blocks[e_idx].instructions);
        let mut copies = Vec::with_capacity(bindings.len());
        let mut pending_work = Some(a_work);
        let mut pending_e_edges = Some(e_provenance.edges);
        let mut next_copy_id = first_id;
        for binding in &bindings {
            let selected_instructions::SelectedValueTransport::Registers {
                argument,
                parameter,
            } = binding.transport
            else {
                continue;
            };
            let id = SelectedInstructionId(next_copy_id);
            next_copy_id += 1;
            let mut provenance = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    values: vec![binding.semantic.parameter],
                    ..Default::default()
                },
            );
            if let Some(work) = pending_work.take().filter(|work| !work.is_empty()) {
                provenance.edges.extend(a_edge);
                provenance.work = work;
            }
            if let Some(extra_edges) = pending_e_edges.take() {
                provenance.edges.extend(extra_edges);
            }
            provenance.edges.extend(e_edge);
            provenance.edges.sort();
            provenance.edges.dedup();
            let class = function.virtual_registers[parameter.0 as usize].class;
            let (kind, copy_row) = if class == copy_rows.copy_i64_class {
                (SelectedInstructionKind::CopyI64, copy_rows.copy_i64_row)
            } else if let Some((_, row, vec_class)) = copy_rows.copy_128
                && class == vec_class
            {
                (SelectedInstructionKind::PackedCopy128Reg, row)
            } else if let Some((_, row, vec_class)) = copy_rows.copy_256
                && class == vec_class
            {
                (SelectedInstructionKind::PackedCopy256Reg, row)
            } else {
                unreachable!("checked above")
            };
            copies.push(instruction_from_row(
                id,
                kind,
                &[argument, parameter],
                provenance,
                copy_row,
            )?);
            function.virtual_registers[parameter.0 as usize].origin =
                VirtualRegisterOrigin::InstructionResult {
                    instruction: id,
                    source_value: binding.semantic.parameter,
                };
        }
        debug_assert!(pending_work.is_none_or(|work| work.is_empty()));
        let a_len = (function.blocks[a_idx].instructions.len()
            + e_instructions.len()
            + copies.len()) as u32;
        let b_instructions = std::mem::take(&mut function.blocks[b_idx].instructions);
        let mut b_terminator = function.blocks[b_idx].terminator.clone();
        if let Some(extra_edges) = pending_e_edges.take().filter(|edges| !edges.is_empty())
            && let SelectedTerminator::Jump { instruction, .. } = &mut b_terminator
        {
            let mut edges = extra_edges;
            edges.extend(std::mem::take(&mut instruction.provenance.edges));
            edges.sort();
            edges.dedup();
            instruction.provenance.edges = edges;
        }
        let a_block = &mut function.blocks[a_idx];
        a_block.instructions.extend(e_instructions);
        a_block.instructions.extend(copies);
        a_block.instructions.extend(b_instructions);
        a_block.terminator = b_terminator;
        for settlement in &mut function.boundary_settlements {
            if settlement.block == b_id {
                settlement.block = a_id;
                settlement.instruction_index += a_len;
            }
        }
        let removed: Vec<bool> = function
            .blocks
            .iter()
            .map(|block| block.id == e_id || block.id == b_id)
            .collect();
        remove_blocks(&mut function.blocks, &removed);
    }
}

/// Removes blocks marked in `removed` in place while keeping the rest in order.
fn remove_blocks(blocks: &mut SelectedBlocks, removed: &[bool]) {
    let mut rows: Vec<&mut SelectedBlock> = blocks.iter_mut().collect();
    let mut kept = 0;
    for (index, &gone) in removed.iter().enumerate() {
        if gone {
            continue;
        }
        if kept != index {
            let (front, back) = rows.split_at_mut(index);
            std::mem::swap(&mut *front[kept], &mut *back[0]);
        }
        kept += 1;
    }
    blocks.truncate(kept);
}

/// Threads `Semantic` edges past trivial empty `Jump` blocks (no instructions, no live
/// bindings, no structural payload, no work/edges/obligations) directly to the terminal
/// `SelectedBlockOrigin::Source` block, respecting Stage 12 `ordinary::derive_order`
/// fallthrough constraints, and removes unreachable blocks.
pub(crate) fn thread_trivial_jump_blocks(function: &mut SelectedFunction) -> bool {
    let mut changed = false;
    loop {
        let mut block_param_blocks: BTreeSet<SelectedBlockId> = BTreeSet::new();
        for reg in &function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
                block_param_blocks.insert(block);
            }
        }
        let by_id: HashMap<SelectedBlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut trivial_next: HashMap<SelectedBlockId, SelectedBlockId> = HashMap::new();
        for block in &function.blocks {
            if block.id == function.entry_block
                || !block.instructions.is_empty()
                || block_param_blocks.contains(&block.id)
                || !matches!(
                    block.origin,
                    SelectedBlockOrigin::Source(_)
                        | SelectedBlockOrigin::EdgeTransfer { .. }
                        | SelectedBlockOrigin::Operation { .. }
                )
            {
                continue;
            }
            let SelectedTerminator::Jump {
                instruction: j_inst,
                successor: j_succ,
            } = &block.terminator
            else {
                continue;
            };
            if j_succ.block == block.id
                || j_succ.bindings.iter().any(|binding| {
                    binding.transport != selected_instructions::SelectedValueTransport::Unused
                })
                || !j_succ.structural_bindings.is_empty()
                || j_succ.structural_case.is_some()
                || !j_succ.work.is_empty()
                || !j_inst.provenance.work.is_empty()
                || !j_inst.provenance.edges.is_empty()
                || !j_inst.provenance.obligations.is_empty()
            {
                continue;
            }
            trivial_next.insert(block.id, j_succ.block);
        }
        if trivial_next.is_empty() {
            break;
        }
        let mut resolved: HashMap<SelectedBlockId, (SelectedBlockId, BlockId)> = HashMap::new();
        for &start in trivial_next.keys() {
            let mut cur = start;
            let mut visited = BTreeSet::new();
            while let Some(&next) = trivial_next.get(&cur) {
                if !visited.insert(cur) {
                    break;
                }
                cur = next;
            }
            if cur != start
                && let Some(&idx) = by_id.get(&cur)
                && matches!(function.blocks[idx].origin, SelectedBlockOrigin::Source(_))
            {
                resolved.insert(start, (cur, function.blocks[idx].source_block()));
            }
        }
        if resolved.is_empty() {
            break;
        }
        let mut fallthrough_pred_counts: HashMap<SelectedBlockId, usize> = HashMap::new();
        let mut fallthrough_next: HashMap<SelectedBlockId, SelectedBlockId> = HashMap::new();
        for block in &function.blocks {
            let fallthrough = match &block.terminator {
                SelectedTerminator::ConditionalBranch { when_zero, .. }
                | SelectedTerminator::ConditionalBranchZero {
                    when_nonzero: when_zero,
                    ..
                }
                | SelectedTerminator::ConditionalBranchU64LessThan {
                    when_not_less: when_zero,
                    ..
                }
                | SelectedTerminator::ConditionalBranchI64LessThan {
                    when_not_less: when_zero,
                    ..
                }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    when_less: when_zero,
                    ..
                }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                    when_less: when_zero,
                    ..
                } => Some(when_zero.block),
                _ => None,
            };
            if let Some(target) = fallthrough {
                *fallthrough_pred_counts.entry(target).or_insert(0) += 1;
                fallthrough_next.insert(block.id, target);
            }
        }
        let entry_block = function.entry_block;
        let mut step_changed = false;
        for block in &mut function.blocks {
            if !matches!(
                block.origin,
                SelectedBlockOrigin::Source(_)
                    | SelectedBlockOrigin::CaseDispatch { .. }
                    | SelectedBlockOrigin::Operation { .. }
            ) {
                continue;
            }
            let block_id = block.id;
            let is_cond = matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            );
            let succs = terminator_successors_mut(&mut block.terminator);
            let total_succs = succs.len();
            for (ord, edge) in succs.into_iter().enumerate() {
                if edge.role != SelectedSuccessorRole::Semantic
                    || edge.bindings.iter().any(|binding| {
                        binding.transport != selected_instructions::SelectedValueTransport::Unused
                    })
                    || !edge.structural_bindings.is_empty()
                    || edge.structural_case.is_some()
                    || !edge.work.is_empty()
                {
                    continue;
                }
                let Some(&(target_block, target_source_block)) = resolved.get(&edge.block) else {
                    continue;
                };
                if target_block == edge.block {
                    continue;
                }
                let is_fallthrough = is_cond && total_succs == 2 && ord == 1;
                if is_fallthrough {
                    if target_block == entry_block
                        || target_block == block_id
                        || fallthrough_pred_counts
                            .get(&target_block)
                            .copied()
                            .unwrap_or(0)
                            != 0
                    {
                        continue;
                    }
                    let mut cycle = false;
                    let mut cursor = Some(target_block);
                    for _ in 0..fallthrough_next.len() {
                        let Some(next) = cursor else { break };
                        if next == block_id {
                            cycle = true;
                            break;
                        }
                        cursor = fallthrough_next.get(&next).copied();
                    }
                    if cycle {
                        continue;
                    }
                    if let Some(count) = fallthrough_pred_counts.get_mut(&edge.block) {
                        *count = count.saturating_sub(1);
                    }
                    *fallthrough_pred_counts.entry(target_block).or_insert(0) += 1;
                    fallthrough_next.insert(block_id, target_block);
                }
                edge.block = target_block;
                edge.source_target = target_source_block;
                edge.bindings.clear();
                step_changed = true;
            }
        }
        if !step_changed {
            break;
        }
        // Prune blocks now unreachable from `entry_block`.
        let by_id: HashMap<SelectedBlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut reachable = vec![false; function.blocks.len()];
        if let Some(&entry_idx) = by_id.get(&function.entry_block) {
            let mut stack = vec![entry_idx];
            reachable[entry_idx] = true;
            while let Some(idx) = stack.pop() {
                for succ in terminator_successors(&function.blocks[idx].terminator) {
                    if let Some(&next) = by_id.get(&succ.block)
                        && !reachable[next]
                    {
                        reachable[next] = true;
                        stack.push(next);
                    }
                }
            }
            let removed: Vec<bool> = reachable.into_iter().map(|r| !r).collect();
            if removed.iter().any(|&r| r) {
                remove_blocks(&mut function.blocks, &removed);
            }
        }
        changed = true;
    }
    changed
}

/// Merges each single-predecessor block into its predecessor when the jump carries no work
/// or bindings. One forward pass suffices: merging `b2` into `b1` preserves all other
/// predecessor counts and cannot unlock merges for earlier blocks, so re-checking `b1` in
/// place reaches the same fixpoint.
pub(crate) fn merge_single_predecessor_blocks(function: &mut SelectedFunction) {
    if function.blocks.len() <= 1 {
        return;
    }

    let mut block_param_blocks: BTreeSet<SelectedBlockId> = BTreeSet::new();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            block_param_blocks.insert(block);
        }
    }
    // Only Stage 09's `StructuralBlockParameter` view descriptors and `NormalizedForeignCall`
    // results match `SelectedMemoryAccessOrigin::Block(owner)` against `block.source_block()`.
    let mut block_origin_memory_access_blocks: Vec<semantic_vocabulary::BlockId> =
        function
            .memory_accesses
            .iter()
            .filter_map(|access| match (access.origin, access.role) {
                (
                    selected_instructions::SelectedMemoryAccessOrigin::Block(owner),
                    selected_instructions::SelectedMemoryAccessRole::AddressLocal {
                        slot:
                            selected_instructions::LocalStorageSlotId::StructuralBlockParameter {
                                ..
                            },
                    },
                ) => Some(owner),
                _ => None,
            })
            .collect();
    block_origin_memory_access_blocks.sort_unstable();
    block_origin_memory_access_blocks.dedup();

    // Merge intra-source-block chains first so multi-block inlined `OperationContinuation`
    // regions collapse to their enclosing `Semantic` terminator before cross-source merging.
    for same_source_only in [true, false] {
        let mut removed = vec![false; function.blocks.len()];
        let index_by_id: HashMap<SelectedBlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut pred_counts = vec![0usize; function.blocks.len()];
        for block in function.blocks.iter() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&dst) = index_by_id.get(&succ.block) {
                    pred_counts[dst] += 1;
                }
            }
        }

        for b1_idx in 0..function.blocks.len() {
            if removed[b1_idx] {
                continue;
            }
            loop {
                let (b2_idx, b1_id, b2_id, b1_jump_prov, b1_edge_work) = {
                    let b1 = &function.blocks[b1_idx];
                    if matches!(
                        b1.origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                            | SelectedBlockOrigin::CaseDispatch { .. }
                    ) {
                        break;
                    }
                    let SelectedTerminator::Jump {
                        instruction: jump_inst,
                        successor,
                    } = &b1.terminator
                    else {
                        break;
                    };
                    if successor.bindings.iter().any(|binding| {
                        binding.transport != selected_instructions::SelectedValueTransport::Unused
                    }) || !successor.structural_bindings.is_empty()
                        || successor.structural_case.is_some()
                    {
                        break;
                    }
                    let Some(&b2_idx) = index_by_id.get(&successor.block) else {
                        break;
                    };
                    if b1_idx == b2_idx || removed[b2_idx] {
                        break;
                    }
                    let b2 = &function.blocks[b2_idx];
                    let source_ok = if same_source_only {
                        b1.source_block() == b2.source_block()
                    } else {
                        block_origin_memory_access_blocks
                            .binary_search(&b2.source_block())
                            .is_err()
                            && !b2.instructions.iter().any(|inst| {
                                matches!(
                                    inst.kind,
                                    SelectedInstructionKind::NormalizedForeignCall { .. }
                                )
                            })
                    };
                    let has_any_continuation =
                        terminator_successors(&b2.terminator).iter().any(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::OperationContinuation { .. }
                                    | SelectedSuccessorRole::EdgeTransferContinuation
                                    | SelectedSuccessorRole::CaseDispatchContinuation
                            )
                        });
                    let has_nonsemantic_continuation =
                        terminator_successors(&b2.terminator).iter().any(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::EdgeTransferContinuation
                                    | SelectedSuccessorRole::CaseDispatchContinuation
                            ) || (!same_source_only
                                && matches!(
                                    next.role,
                                    SelectedSuccessorRole::OperationContinuation { .. }
                                ))
                        });
                    let b2_term_is_jump_or_branch = matches!(
                        b2.terminator,
                        SelectedTerminator::Jump { .. }
                            | SelectedTerminator::ConditionalBranch { .. }
                            | SelectedTerminator::ConditionalBranchZero { .. }
                            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    );
                    let b2_term_is_semantic = (b2_term_is_jump_or_branch
                        || matches!(
                            b2.terminator,
                            SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. }
                        ))
                        && !has_any_continuation;
                    // `OperationContinuation` terminators may absorb extra `operations`/`values`
                    // from a merged jump while keeping `work`, `edges`, and `obligations` empty
                    // (matching Stage 15 `implementation_successor` attribution).
                    let b2_term_accepts_op_only = b2_term_is_jump_or_branch
                        && terminator_successors(&b2.terminator).iter().all(|next| {
                            matches!(
                                next.role,
                                SelectedSuccessorRole::Semantic
                                    | SelectedSuccessorRole::OperationContinuation { .. }
                            )
                        });
                    let has_work_or_edge_payload = !jump_inst.provenance.work.is_empty()
                        || !jump_inst.provenance.edges.is_empty()
                        || !jump_inst.provenance.obligations.is_empty()
                        || !successor.work.is_empty();
                    let has_payload_to_transfer =
                        !jump_inst.provenance.is_empty() || !successor.work.is_empty();
                    let payload_ok = !has_payload_to_transfer
                        || b2_term_is_semantic
                        || (!has_work_or_edge_payload && b2_term_accepts_op_only);
                    if b2.id == function.entry_block
                        || pred_counts[b2_idx] != 1
                        || !source_ok
                        || block_param_blocks.contains(&b2.id)
                        || !matches!(
                            b2.origin,
                            SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                        )
                        || matches!(
                            b2.terminator,
                            SelectedTerminator::OperationTrap { .. }
                                | SelectedTerminator::OperationInvokeNoNormal { .. }
                        )
                        || has_nonsemantic_continuation
                        || !payload_ok
                    {
                        break;
                    }
                    (
                        b2_idx,
                        b1.id,
                        b2.id,
                        jump_inst.provenance.clone().into_data(),
                        successor.work.clone(),
                    )
                };

                let b2_instructions = std::mem::take(&mut function.blocks[b2_idx].instructions);
                let mut b2_terminator = function.blocks[b2_idx].terminator.clone();
                if !b1_jump_prov.is_empty() || !b1_edge_work.is_empty() {
                    let tp = match &mut b2_terminator {
                        SelectedTerminator::Return { instruction, .. }
                        | SelectedTerminator::TailCall { instruction, .. }
                        | SelectedTerminator::Jump { instruction, .. }
                        | SelectedTerminator::ConditionalBranch { instruction, .. }
                        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
                        | SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction, ..
                        }
                        | SelectedTerminator::ConditionalBranchI64LessThan {
                            instruction, ..
                        }
                        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            instruction,
                            ..
                        }
                        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                            instruction,
                            ..
                        } => &mut instruction.provenance,
                        _ => unreachable!("checked b2_term_is_semantic"),
                    };
                    merge_provenance_and_work(tp, b1_jump_prov, b1_edge_work);
                }
                let b1_orig_len = function.blocks[b1_idx].instructions.len() as u32;
                let b1_mut = &mut function.blocks[b1_idx];
                b1_mut.instructions.extend(b2_instructions);
                b1_mut.terminator = b2_terminator;

                for settlement in &mut function.boundary_settlements {
                    if settlement.block == b2_id {
                        settlement.block = b1_id;
                        settlement.instruction_index += b1_orig_len;
                    }
                }
                removed[b2_idx] = true;
            }
        }

        if removed.iter().any(|&r| r) {
            remove_blocks(&mut function.blocks, &removed);
        }
    }
}

/// Folds 2-arm IEEE-754 float compare-and-select diamonds on x86-64 into branchless
/// `NearestIeeeFloatArithmetic { Minimum | Maximum }` (`vminss`/`vmaxss`/`vminsd`/`vmaxsd`),
/// which match `(src1 < src2) ? src1 : src2` and `(src1 > src2) ? src1 : src2` bit-for-bit
/// for all IEEE-754 inputs including `NaN` and `±0.0`.
fn fold_branchless_float_minmax_diamonds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
    use semantic_vocabulary::{IeeeFloatComparisonOperation as FloatCmp, ValueId};

    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return false;
    }
    let keys = environment.selected_keys();
    let Some(float_key) = keys.ieee_float_arithmetic else {
        return false;
    };
    let Some(float_row) = environment.constraint(float_key) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if float_row.operands.len() != 3 {
        return false;
    }
    let gp_class = float_row.operands[2].class;

    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0)
        .max()
        .map_or(0, |m| m.saturating_add(1));
    let mut next_value_id: u64 = function
        .virtual_registers
        .iter()
        .filter_map(|r| match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                Some(source_value.get())
            }
            _ => None,
        })
        .max()
        .map_or(1, |m| m.saturating_add(1));

    let mut any_changed = false;
    for _ in 0..32 {
        let block_index: HashMap<SelectedBlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut pred_counts = vec![0usize; function.blocks.len()];
        for b in &function.blocks {
            for succ in terminator_successors(&b.terminator) {
                if let Some(&idx) = block_index.get(&succ.block) {
                    pred_counts[idx] += 1;
                }
            }
        }
        let mut use_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
        for b in &function.blocks {
            for inst in &b.instructions {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        *use_counts.entry(op.virtual_register).or_insert(0) += 1;
                    }
                }
            }
            for op in &terminator_instruction(&b.terminator).operands {
                *use_counts.entry(op.virtual_register).or_insert(0) += 1;
            }
            for succ in terminator_successors(&b.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                        *use_counts.entry(argument).or_insert(0) += 1;
                    }
                }
            }
        }

        let mut matched: Option<(
            usize,
            Vec<usize>,
            selected_instructions::IeeeFloatArithmeticForm,
            VirtualRegisterId,
            VirtualRegisterId,
            usize,
            VirtualRegisterId,
            selected_instructions::SelectedSuccessor,
            SelectedInstructionId,
            usize,
        )> = None;

        // Follow 0 or 1 single-predecessor Jump blocks (e.g., `ArmBlock -> EdgeTransfer -> Join`).
        // `EdgeTransfer` blocks may contain pure `Copy` chains (snapshot + transfer); trace those
        // copies back to their source virtual registers.
        let resolve_arm =
            |start_idx: usize| -> Option<(
                Vec<usize>,
                &selected_instructions::SelectedSuccessor,
                HashMap<VirtualRegisterId, VirtualRegisterId>,
            )> {
                let mut chain = Vec::new();
                let mut copy_map: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
                let mut cur = start_idx;
                for _ in 0..2 {
                    if pred_counts[cur] != 1 {
                        return None;
                    }
                    let is_edge_transfer = matches!(
                        function.blocks[cur].origin,
                        SelectedBlockOrigin::EdgeTransfer { .. }
                    );
                    if !function.blocks[cur].instructions.is_empty() {
                        if !is_edge_transfer {
                            return None;
                        }
                        for inst in &function.blocks[cur].instructions {
                            if !matches!(inst.kind, SelectedInstructionKind::CopyI64)
                                || inst.operands.len() != 2
                                || !inst.provenance.obligations.is_empty()
                            {
                                return None;
                            }
                            let src = inst.operands[0].virtual_register;
                            let dst = inst.operands[1].virtual_register;
                            let root = copy_map.get(&src).copied().unwrap_or(src);
                            copy_map.insert(dst, root);
                        }
                    }
                    let SelectedTerminator::Jump {
                        instruction: j_inst,
                        successor,
                    } = &function.blocks[cur].terminator
                    else {
                        return None;
                    };
                    if !j_inst.provenance.obligations.is_empty()
                        || successor.structural_case.is_some()
                        || !successor.structural_bindings.is_empty()
                    {
                        return None;
                    }
                    chain.push(cur);
                    let &next_idx = block_index.get(&successor.block)?;
                    if matches!(
                        function.blocks[next_idx].origin,
                        SelectedBlockOrigin::Source(_)
                    ) {
                        return Some((chain, successor, copy_map));
                    }
                    if successor.bindings.iter().any(|b| {
                        b.transport != selected_instructions::SelectedValueTransport::Unused
                    }) {
                        return None;
                    }
                    cur = next_idx;
                }
                None
            };

        for (c_idx, c_block) in function.blocks.iter().enumerate() {
            if !matches!(c_block.origin, SelectedBlockOrigin::Source(_)) {
                continue;
            }
            let SelectedTerminator::ConditionalBranch {
                instruction: br_inst,
                when_nonzero,
                when_zero,
            } = &c_block.terminator
            else {
                continue;
            };
            let case_has_payload =
                |sc: &Option<selected_instructions::SelectedStructuralCaseEdge>| {
                    sc.as_ref().is_some_and(|c| {
                        c.payloads.iter().any(|p| {
                            !matches!(
                                p.transport,
                                selected_instructions::SelectedCasePayloadTransport::Unused
                            )
                        })
                    })
                };
            let work_units = |w: &[operation_evidence::provenance::WorkSettlement]| -> u64 {
                w.iter().map(|s| s.units).sum()
            };
            if when_nonzero.block == when_zero.block
                || !when_nonzero.bindings.is_empty()
                || !when_nonzero.structural_bindings.is_empty()
                || case_has_payload(&when_nonzero.structural_case)
                || !when_zero.bindings.is_empty()
                || !when_zero.structural_bindings.is_empty()
                || case_has_payload(&when_zero.structural_case)
                || work_units(&when_nonzero.work) != work_units(&when_zero.work)
            {
                continue;
            }
            let n = c_block.instructions.len();
            if n < 2 {
                continue;
            }
            let cmpz_inst = &c_block.instructions[n - 1];
            let (cmp_idx, pop_count, true_is_when_zero) = match cmpz_inst.kind {
                SelectedInstructionKind::CompareI64Zero if cmpz_inst.operands.len() == 1 => {
                    (n - 2, 2usize, false)
                }
                SelectedInstructionKind::CompareI64Immediate { immediate }
                    if cmpz_inst.operands.len() == 1
                        && matches!(
                            immediate,
                            semantic_vocabulary::IntegerValue::Signed(1)
                                | semantic_vocabulary::IntegerValue::Unsigned(1)
                        ) =>
                {
                    (n - 2, 2usize, true)
                }
                SelectedInstructionKind::CompareI64 if cmpz_inst.operands.len() == 2 && n >= 3 => {
                    let mat_inst = &c_block.instructions[n - 2];
                    let is_one = matches!(
                        mat_inst.kind,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Signed(1)
                                | semantic_vocabulary::IntegerValue::Unsigned(1)
                        }
                    ) && mat_inst.operands.len() == 1
                        && mat_inst.provenance.edges.is_empty()
                        && mat_inst.provenance.obligations.is_empty()
                        && cmpz_inst.operands[1].virtual_register
                            == mat_inst.operands[0].virtual_register
                        && use_counts
                            .get(&mat_inst.operands[0].virtual_register)
                            .copied()
                            == Some(1);
                    if !is_one {
                        continue;
                    }
                    (n - 3, 3usize, true)
                }
                _ => continue,
            };
            let cmp_inst = &c_block.instructions[cmp_idx];
            let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = cmp_inst.kind else {
                continue;
            };
            let FloatOp::Compare(cmp_op) = form.operation else {
                continue;
            };
            if !matches!(cmp_op, FloatCmp::Less | FloatCmp::Greater)
                || cmp_inst.operands.len() != 3
                || !cmp_inst.provenance.edges.is_empty()
                || !cmp_inst.provenance.obligations.is_empty()
                || !cmpz_inst.provenance.edges.is_empty()
                || !cmpz_inst.provenance.obligations.is_empty()
            {
                continue;
            }
            let lhs = cmp_inst.operands[0].virtual_register;
            let rhs = cmp_inst.operands[1].virtual_register;
            let cmp_bool = cmp_inst.operands[2].virtual_register;
            if cmpz_inst.operands[0].virtual_register != cmp_bool
                || use_counts.get(&cmp_bool).copied() != Some(1)
            {
                continue;
            }
            let (true_edge, false_edge) = if true_is_when_zero {
                (when_zero, when_nonzero)
            } else {
                (when_nonzero, when_zero)
            };
            if true_edge.psi_edge.is_none() {
                continue;
            }
            let (Some(&t_start), Some(&f_start)) = (
                block_index.get(&true_edge.block),
                block_index.get(&false_edge.block),
            ) else {
                continue;
            };
            let (Some((t_chain, t_succ, t_copies)), Some((f_chain, f_succ, f_copies))) =
                (resolve_arm(t_start), resolve_arm(f_start))
            else {
                continue;
            };
            if t_succ.block != f_succ.block
                || t_succ.source_target != f_succ.source_target
                || t_succ.bindings.len() != f_succ.bindings.len()
                || work_units(&t_succ.work) != work_units(&f_succ.work)
            {
                continue;
            }
            let resolve_arg =
                |v: VirtualRegisterId, map: &HashMap<VirtualRegisterId, VirtualRegisterId>| {
                    map.get(&v).copied().unwrap_or(v)
                };
            // Find the single binding index where `t_succ` and `f_succ` differ (after chasing arm copies).
            let mut diff_idx: Option<usize> = None;
            let mut bindings_ok = true;
            let mut merged_other_args: Vec<(usize, VirtualRegisterId)> = Vec::new();
            for (idx, (tb, fb)) in t_succ.bindings.iter().zip(&f_succ.bindings).enumerate() {
                if tb.semantic.parameter != fb.semantic.parameter
                    || tb.semantic.scalar_type != fb.semantic.scalar_type
                {
                    bindings_ok = false;
                    break;
                }
                match (tb.transport, fb.transport) {
                    (
                        SelectedValueTransport::Registers {
                            argument: ta,
                            parameter: tp,
                        },
                        SelectedValueTransport::Registers {
                            argument: fa,
                            parameter: fp,
                        },
                    ) if tp == fp => {
                        let ta_root = resolve_arg(ta, &t_copies);
                        let fa_root = resolve_arg(fa, &f_copies);
                        if ta_root != fa_root {
                            if diff_idx.is_some() {
                                bindings_ok = false;
                                break;
                            }
                            diff_idx = Some(idx);
                        } else if ta != ta_root {
                            merged_other_args.push((idx, ta_root));
                        }
                    }
                    (a, b) if a == b => {}
                    _ => {
                        bindings_ok = false;
                        break;
                    }
                }
            }
            let Some(diff_idx) = diff_idx.filter(|_| bindings_ok) else {
                continue;
            };
            let (
                SelectedValueTransport::Registers {
                    argument: t_arg_raw,
                    parameter: param_vreg,
                },
                SelectedValueTransport::Registers {
                    argument: f_arg_raw,
                    parameter: f_param_vreg,
                },
            ) = (
                t_succ.bindings[diff_idx].transport,
                f_succ.bindings[diff_idx].transport,
            )
            else {
                continue;
            };
            if param_vreg != f_param_vreg {
                continue;
            }
            let t_arg = resolve_arg(t_arg_raw, &t_copies);
            let f_arg = resolve_arg(f_arg_raw, &f_copies);
            let (minmax_op, op0, op1) = match (
                cmp_op,
                t_arg == lhs && f_arg == rhs,
                t_arg == rhs && f_arg == lhs,
            ) {
                (FloatCmp::Less, true, _) => (FloatOp::Minimum, lhs, rhs),
                (FloatCmp::Less, _, true) => (FloatOp::Maximum, rhs, lhs),
                (FloatCmp::Greater, true, _) => (FloatOp::Maximum, lhs, rhs),
                (FloatCmp::Greater, _, true) => (FloatOp::Minimum, rhs, lhs),
                _ => continue,
            };
            let mut merged_succ = t_succ.clone();
            for (idx, root_arg) in merged_other_args {
                if let SelectedValueTransport::Registers { argument, .. } =
                    &mut merged_succ.bindings[idx].transport
                {
                    *argument = root_arg;
                }
            }
            merged_succ.role = SelectedSuccessorRole::Semantic;
            merged_succ.psi_edge = true_edge.psi_edge;
            merged_succ.structural_case = None;
            let mut merged_work = true_edge.work.clone();
            merged_work.extend(merged_succ.work);
            merged_succ.work = merged_work;
            let minmax_form = selected_instructions::IeeeFloatArithmeticForm {
                operation: minmax_op,
                format: form.format,
            };
            let mut dead_blocks = t_chain;
            dead_blocks.extend(f_chain);
            matched = Some((
                c_idx,
                dead_blocks,
                minmax_form,
                op0,
                op1,
                diff_idx,
                param_vreg,
                merged_succ,
                br_inst.id,
                pop_count,
            ));
            break;
        }

        let Some((
            c_idx,
            dead_blocks,
            minmax_form,
            op0,
            op1,
            diff_idx,
            param_vreg,
            mut merged_succ,
            br_inst_id,
            pop_count,
        )) = matched
        else {
            break;
        };

        let mut popped = Vec::with_capacity(pop_count);
        for _ in 0..pop_count {
            popped.push(function.blocks[c_idx].instructions.pop().unwrap());
        }
        let cmp_inst = popped.pop().unwrap();
        let mut combined_prov = cmp_inst.provenance;
        for extra in popped.into_iter().rev() {
            combined_prov
                .operations
                .extend(extra.provenance.operations.iter().copied());
            combined_prov
                .work
                .extend(extra.provenance.work.iter().cloned());
        }

        let minmax_vreg = VirtualRegisterId(next_vreg_id);
        next_vreg_id = next_vreg_id.saturating_add(1);
        let minmax_sv = ValueId::new(next_value_id).expect("non-zero ValueId");
        next_value_id = next_value_id.saturating_add(1);
        function.virtual_registers.push(VirtualRegister {
            id: minmax_vreg,
            scalar_type: ScalarType::IeeeFloat(minmax_form.format),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: cmp_inst.id,
                source_value: minmax_sv,
            },
            definition_site: None,
            entry_fixed_view: None,
        });

        let minmax_operands = float_row
            .operands
            .iter()
            .zip([op0, op1, minmax_vreg])
            .map(|(op, vreg)| SelectedOperand {
                operand: op.operand,
                virtual_register: vreg,
                access: op.access,
                class: op.class,
                fixed_view: op.fixed_view,
                tied_to: op.tied_to,
                early_clobber: op.early_clobber,
            })
            .collect();
        function.blocks[c_idx]
            .instructions
            .push(SelectedInstruction {
                id: cmp_inst.id,
                kind: SelectedInstructionKind::NearestIeeeFloatArithmetic { form: minmax_form },
                constraint: float_key,
                operands: minmax_operands,
                implicit_uses: float_row.implicit_uses.clone(),
                implicit_defs: float_row.implicit_defs.clone(),
                clobbers: float_row.clobbers.clone(),
                provenance: combined_prov,
            });

        merged_succ.bindings[diff_idx].semantic.argument = minmax_sv;
        merged_succ.bindings[diff_idx].transport = SelectedValueTransport::Registers {
            argument: minmax_vreg,
            parameter: param_vreg,
        };

        let mut jump_prov = terminator_instruction(&function.blocks[c_idx].terminator)
            .provenance
            .clone();
        for &dead_idx in &dead_blocks {
            let dp = terminator_instruction(&function.blocks[dead_idx].terminator)
                .provenance
                .clone();
            jump_prov.operations.extend(dp.operations.iter().copied());
            jump_prov.work.extend(dp.work.iter().cloned());
        }

        function.blocks[c_idx].terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: br_inst_id,
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: jump_row.implicit_uses.clone(),
                implicit_defs: jump_row.implicit_defs.clone(),
                clobbers: jump_row.clobbers.clone(),
                provenance: jump_prov,
            },
            successor: merged_succ,
        };

        // Remove the dead arm blocks.
        let mut removed = vec![false; function.blocks.len()];
        for &dead_idx in &dead_blocks {
            removed[dead_idx] = true;
        }
        remove_blocks(&mut function.blocks, &removed);
        any_changed = true;
    }
    any_changed
}

/// Cancels redundant intra-block `Float32ToBits(BitsToFloat32(g))` /
/// `BitsToFloat32(Float32ToBits(f))` (and f64) roundtrips from nested float inlining.
fn cancel_float_bit_roundtrips(function: &mut SelectedFunction) {
    if !function.normalized_foreign_calls.is_empty() {
        return;
    }
    for _ in 0..16 {
        let mut def_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
        let mut reg_class: HashMap<VirtualRegisterId, RegisterClassId> = HashMap::new();
        for reg in &function.virtual_registers {
            reg_class.insert(reg.id, reg.class);
            if matches!(
                reg.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. }
            ) {
                *def_counts.entry(reg.id).or_default() += 1;
            }
        }
        for block in &function.blocks {
            for inst in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        *def_counts.entry(op.virtual_register).or_default() += 1;
                    }
                }
            }
        }

        let mut aliases: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
        for block in &function.blocks {
            let mut f32_to_bits: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut bits_to_f32: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut f64_to_bits: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut bits_to_f64: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            for inst in &block.instructions {
                if inst.operands.len() != 2
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Def
                    || inst.operands[0].fixed_view.is_some()
                    || inst.operands[1].fixed_view.is_some()
                    || inst.operands[1].early_clobber
                {
                    continue;
                }
                let src = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if def_counts.get(&src).copied().unwrap_or(0) != 1
                    || def_counts.get(&dst).copied().unwrap_or(0) != 1
                {
                    continue;
                }
                match inst.kind {
                    SelectedInstructionKind::CopyI64 => {
                        if let Some(&f) = f32_to_bits.get(&src) {
                            f32_to_bits.insert(dst, f);
                        }
                        if let Some(&f) = f64_to_bits.get(&src) {
                            f64_to_bits.insert(dst, f);
                        }
                    }
                    SelectedInstructionKind::Float32ToBits => {
                        if let Some(&g_orig) = bits_to_f32.get(&src)
                            && reg_class.get(&g_orig) == reg_class.get(&dst)
                        {
                            aliases.insert(dst, g_orig);
                        } else {
                            f32_to_bits.insert(dst, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat32 => {
                        if let Some(&f_orig) = f32_to_bits.get(&src)
                            && reg_class.get(&f_orig) == reg_class.get(&dst)
                        {
                            aliases.insert(dst, f_orig);
                        } else {
                            bits_to_f32.insert(dst, src);
                        }
                    }
                    SelectedInstructionKind::Float64ToBits => {
                        if let Some(&g_orig) = bits_to_f64.get(&src)
                            && reg_class.get(&g_orig) == reg_class.get(&dst)
                        {
                            aliases.insert(dst, g_orig);
                        } else {
                            f64_to_bits.insert(dst, src);
                        }
                    }
                    SelectedInstructionKind::BitsToFloat64 => {
                        if let Some(&f_orig) = f64_to_bits.get(&src)
                            && reg_class.get(&f_orig) == reg_class.get(&dst)
                        {
                            aliases.insert(dst, f_orig);
                        } else {
                            bits_to_f64.insert(dst, src);
                        }
                    }
                    _ => {}
                }
            }
        }

        if aliases.is_empty() {
            break;
        }

        let resolve = |mut v: VirtualRegisterId| -> VirtualRegisterId {
            for _ in 0..32 {
                if let Some(&next) = aliases.get(&v) {
                    if next == v {
                        break;
                    }
                    v = next;
                } else {
                    break;
                }
            }
            v
        };

        let mut changed = false;
        for block in &mut function.blocks {
            for inst in &mut block.instructions {
                for op in &mut inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        let r = resolve(op.virtual_register);
                        if r != op.virtual_register {
                            op.virtual_register = r;
                            changed = true;
                        }
                    }
                }
            }
            for op in &mut terminator_instruction_mut(&mut block.terminator).operands {
                if op.access == RegisterOperandAccess::Use {
                    let r = resolve(op.virtual_register);
                    if r != op.virtual_register {
                        op.virtual_register = r;
                        changed = true;
                    }
                }
            }
            for succ in terminator_successors_mut(&mut block.terminator) {
                for binding in &mut succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } =
                        &mut binding.transport
                    {
                        let r = resolve(*argument);
                        if r != *argument {
                            *argument = r;
                            changed = true;
                        }
                    }
                }
            }
        }

        let mut used: std::collections::HashSet<VirtualRegisterId> =
            std::collections::HashSet::new();
        for block in &function.blocks {
            for inst in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        used.insert(op.virtual_register);
                    }
                }
            }
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                        used.insert(argument);
                    }
                }
            }
        }

        let mut origin_refs: HashMap<SelectedInstructionId, Vec<VirtualRegisterId>> =
            HashMap::new();
        for reg in &function.virtual_registers {
            if let VirtualRegisterOrigin::InstructionScratch { instruction, .. } = reg.origin {
                origin_refs.entry(instruction).or_default().push(reg.id);
            }
        }
        let settlement_blocks: std::collections::HashSet<SelectedBlockId> = function
            .boundary_settlements
            .iter()
            .map(|s| s.block)
            .collect();
        let mut deleted_insts: std::collections::HashSet<SelectedInstructionId> =
            std::collections::HashSet::new();
        for block in &mut function.blocks {
            if settlement_blocks.contains(&block.id) {
                continue;
            }
            let mut new_insts = Vec::with_capacity(block.instructions.len());
            for inst in block.instructions.drain(..) {
                let dst = inst.operands.get(1).map(|o| o.virtual_register);
                let origin_ok = dst.is_some_and(|d| {
                    origin_refs
                        .get(&inst.id)
                        .is_none_or(|vs| vs.iter().all(|&v| v == d))
                });
                let is_dead_xfer = matches!(
                    inst.kind,
                    SelectedInstructionKind::Float32ToBits
                        | SelectedInstructionKind::BitsToFloat32
                        | SelectedInstructionKind::Float64ToBits
                        | SelectedInstructionKind::BitsToFloat64
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && origin_ok
                    && def_counts
                        .get(&inst.operands[1].virtual_register)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && !used.contains(&inst.operands[1].virtual_register);
                if is_dead_xfer {
                    deleted_insts.insert(inst.id);
                    changed = true;
                } else {
                    new_insts.push(inst);
                }
            }
            block.instructions = new_insts;
        }

        if !deleted_insts.is_empty() {
            let mut referenced_vregs: std::collections::HashSet<VirtualRegisterId> =
                std::collections::HashSet::new();
            for block in &function.blocks {
                for inst in block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator)))
                {
                    for op in &inst.operands {
                        referenced_vregs.insert(op.virtual_register);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        {
                            referenced_vregs.insert(argument);
                            referenced_vregs.insert(parameter);
                        }
                    }
                }
            }
            function.virtual_registers.retain(|r| {
                if referenced_vregs.contains(&r.id) {
                    return true;
                }
                !matches!(
                    r.origin,
                    VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                        if deleted_insts.contains(&instruction)
                )
            });
        }

        if !changed {
            break;
        }
    }
}

#[cfg(test)]
pub(crate) mod tests;
