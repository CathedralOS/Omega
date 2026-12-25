// Upper-YMM dataflow analysis, CFG successor helpers, path-sensitive
// `VZeroUpper` verification, and interprocedural reachability BFS.
// Mirrors Omega `ymm_flow.omg` and `cfg.omg`.

use super::*;

pub(super) fn needs_vzeroupper_before_inst(kind: &SelectedInstructionKind) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        // Internal direct Omega-to-Omega calls stay in VEX-encoded code; indirect
        // Callable calls and foreign/hosted boundaries require upper YMM zeroing.
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine().is_none(),
        SelectedInstructionKind::NormalizedForeignCall { .. }
        | SelectedInstructionKind::HostedWriteByteI32 { .. } => true,
        _ => false,
    }
}

pub(super) fn direct_call_target(
    kind: &SelectedInstructionKind,
) -> Option<semantic_vocabulary::MachineId> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match *kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine(),
        _ => None,
    }
}

pub(super) fn is_indirect_callable_call(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::CallAggregate {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::InvokeNoNormal {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::TailCall {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        }
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UpperYmmState {
    Clean,
    Dirty,
    Mixed,
}

impl UpperYmmState {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Clean, Self::Clean) => Self::Clean,
            (Self::Dirty, Self::Dirty) => Self::Dirty,
            _ => Self::Mixed,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum VZeroUpperVerificationError {
    VZeroUpperOnNonAvxPath {
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
        avx_proven: bool,
    },
    DirtyUpperYmmAtCallBoundary {
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
    },
    DirtyUpperYmmAtReturn {
        block: SelectedBlockId,
    },
}

pub(super) fn terminator_successor_blocks(
    terminator: &SelectedTerminator,
) -> [Option<SelectedBlockId>; 2] {
    match terminator {
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor.block), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero.block), Some(when_zero.block)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero.block), Some(when_nonzero.block)],
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => [Some(when_less.block), Some(when_not_less.block)],
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => [Some(when_not_less.block), Some(when_less.block)],
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => [Some(when_less_or_equal.block), Some(when_greater.block)],
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => [Some(when_greater.block), Some(when_less_or_equal.block)],
    }
}

pub(super) fn terminator_successors_mut(
    terminator: &mut SelectedTerminator,
) -> [Option<&mut selected_instructions::SelectedSuccessor>; 2] {
    match terminator {
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero), Some(when_zero)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero), Some(when_nonzero)],
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => [Some(when_less), Some(when_not_less)],
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => [Some(when_not_less), Some(when_less)],
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => [Some(when_less_or_equal), Some(when_greater)],
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => [Some(when_greater), Some(when_less_or_equal)],
    }
}

pub(super) fn build_vec256_vreg_table(
    function: &SelectedFunction,
    vec256_class: RegisterClassId,
) -> Vec<bool> {
    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|vr| vr.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut table = vec![false; max_vreg];
    for vr in &function.virtual_registers {
        if vr.class == vec256_class {
            table[vr.id.0 as usize] = true;
        }
    }
    table
}

// Low ZMMs alias YMMs. Account for wide code even before physical allocation.
pub(super) fn wide_vector_operation(kind: SelectedInstructionKind) -> bool {
    use SelectedInstructionKind as Kind;
    matches!(
        kind,
        Kind::VectorZeroBytes
            | Kind::VectorCopyBytes
            | Kind::StreamingCopy
            | Kind::PackedLoad512 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStoreInteger512 { .. }
            | Kind::PackedCopy512Reg
            | Kind::Vpternlogd512 { .. }
            | Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedInsertHigh256Of512Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedAddF32x16
            | Kind::PackedMulF32x16
            | Kind::PackedFmaF32x16
            | Kind::PackedUsdotAddU8I8x64ToI32x16
    )
}

pub(super) fn instruction_dirties_upper_ymm(
    inst: &SelectedInstruction,
    vec256_vregs: &[bool],
    direct_callee_dirty: &impl Fn(semantic_vocabulary::MachineId) -> bool,
) -> bool {
    if wide_vector_operation(inst.kind) {
        return true;
    }
    if inst.operands.iter().any(|operand| {
        vec256_vregs
            .get(operand.virtual_register.0 as usize)
            .copied()
            .unwrap_or(false)
    }) {
        return true;
    }
    if let Some(target_machine) = direct_call_target(&inst.kind) {
        return direct_callee_dirty(target_machine);
    }
    false
}

pub(super) fn build_block_index_map(function: &SelectedFunction) -> Vec<Option<usize>> {
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut map = vec![None; max_block_id];
    for (block_index, block) in function.blocks.iter().enumerate() {
        map[block.id.0 as usize] = Some(block_index);
    }
    map
}

pub(super) fn compute_upper_ymm_states(
    function: &SelectedFunction,
    entry_state: UpperYmmState,
    vec256_vregs: &[bool],
    direct_callee_dirty: &impl Fn(semantic_vocabulary::MachineId) -> bool,
) -> (Vec<Option<UpperYmmState>>, Vec<Option<UpperYmmState>>) {
    let block_count = function.blocks.len();
    let block_index_by_id = build_block_index_map(function);
    let mut in_state = vec![None; block_count];
    let mut out_state = vec![None; block_count];
    let Some(entry_index) = block_index_by_id
        .get(function.entry_block.0 as usize)
        .copied()
        .flatten()
    else {
        return (in_state, out_state);
    };
    in_state[entry_index] = Some(entry_state);

    let mut changed = true;
    while changed {
        changed = false;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let Some(mut state) = in_state[block_index] else {
                continue;
            };
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper {
                    state = UpperYmmState::Clean;
                } else if instruction_dirties_upper_ymm(inst, vec256_vregs, direct_callee_dirty) {
                    state = UpperYmmState::Dirty;
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            if instruction_dirties_upper_ymm(term_inst, vec256_vregs, direct_callee_dirty) {
                state = UpperYmmState::Dirty;
            }
            if out_state[block_index] != Some(state) {
                out_state[block_index] = Some(state);
            }
            for successor_block in terminator_successor_blocks(&block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(successor_index) = block_index_by_id
                    .get(successor_block.0 as usize)
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let merged = match in_state[successor_index] {
                    None => state,
                    Some(previous) => previous.join(state),
                };
                if in_state[successor_index] != Some(merged) {
                    in_state[successor_index] = Some(merged);
                    changed = true;
                }
            }
        }
    }
    (in_state, out_state)
}

/// Verifies path-sensitive upper-YMM safety across every reachable CFG path:
/// 1. `VZeroUpper` never executes on a path where AVX/YMM has not already been
///    proven executed (preventing SIGILL on non-AVX paths of multiversioned
///    functions).
/// 2. No foreign/indirect/hosted call boundary or (when `emit_before_return`
///    is true) `Return` terminator is reachable with dirty upper YMM registers.
pub(crate) fn verify_path_sensitive_vzeroupper(
    function: &SelectedFunction,
    entry_state: UpperYmmState,
    vec256_class: RegisterClassId,
    emit_before_return: bool,
    direct_callee_dirty: &impl Fn(semantic_vocabulary::MachineId) -> bool,
    call_needs_vzeroupper: &impl Fn(&SelectedInstructionKind) -> bool,
) -> Result<(), VZeroUpperVerificationError> {
    let vec256_vregs = build_vec256_vreg_table(function, vec256_class);
    let block_count = function.blocks.len();
    let block_index_by_id = build_block_index_map(function);
    let Some(entry_index) = block_index_by_id
        .get(function.entry_block.0 as usize)
        .copied()
        .flatten()
    else {
        return Ok(());
    };

    // Track two independent path-sensitive facts per block:
    // - `avx_proven_in` (must-analysis: true iff every path reaching the block
    //   has executed an AVX-256 instruction, so `vzeroupper` cannot SIGILL).
    // - `dirty_in` (may-analysis: true iff some path reaching the block may
    //   still have dirty upper YMM halves).
    let mut avx_proven_in: Vec<Option<bool>> = vec![None; block_count];
    let mut dirty_in: Vec<Option<bool>> = vec![None; block_count];
    avx_proven_in[entry_index] = Some(entry_state == UpperYmmState::Dirty);
    dirty_in[entry_index] = Some(entry_state != UpperYmmState::Clean);

    let mut changed = true;
    while changed {
        changed = false;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let (Some(mut avx_proven), Some(mut dirty)) =
                (avx_proven_in[block_index], dirty_in[block_index])
            else {
                continue;
            };
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper {
                    dirty = false;
                } else if instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty) {
                    avx_proven = true;
                    dirty = true;
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            if instruction_dirties_upper_ymm(term_inst, &vec256_vregs, direct_callee_dirty) {
                avx_proven = true;
                dirty = true;
            }
            for successor_block in terminator_successor_blocks(&block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(successor_index) = block_index_by_id
                    .get(successor_block.0 as usize)
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let next_avx = match avx_proven_in[successor_index] {
                    None => avx_proven,
                    Some(previous) => previous && avx_proven,
                };
                let next_dirty = match dirty_in[successor_index] {
                    None => dirty,
                    Some(previous) => previous || dirty,
                };
                if avx_proven_in[successor_index] != Some(next_avx) {
                    avx_proven_in[successor_index] = Some(next_avx);
                    changed = true;
                }
                if dirty_in[successor_index] != Some(next_dirty) {
                    dirty_in[successor_index] = Some(next_dirty);
                    changed = true;
                }
            }
        }
    }

    for (block_index, block) in function.blocks.iter().enumerate() {
        let (Some(mut avx_proven), Some(mut dirty)) =
            (avx_proven_in[block_index], dirty_in[block_index])
        else {
            continue;
        };
        for inst in &block.instructions {
            if inst.kind == SelectedInstructionKind::VZeroUpper {
                if !avx_proven {
                    return Err(VZeroUpperVerificationError::VZeroUpperOnNonAvxPath {
                        block: block.id,
                        instruction: inst.id,
                        avx_proven,
                    });
                }
                dirty = false;
            } else if call_needs_vzeroupper(&inst.kind) {
                if dirty {
                    return Err(VZeroUpperVerificationError::DirtyUpperYmmAtCallBoundary {
                        block: block.id,
                        instruction: inst.id,
                    });
                }
            } else if instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty) {
                avx_proven = true;
                dirty = true;
            }
        }
        if emit_before_return
            && matches!(block.terminator, SelectedTerminator::Return { .. })
            && dirty
        {
            return Err(VZeroUpperVerificationError::DirtyUpperYmmAtReturn { block: block.id });
        }
    }
    Ok(())
}

/// O(F + E) backward BFS over reversed CSR direct-call edges: marks every
/// transitive caller of any YMM-dirty function.
pub(super) fn propagate_dirty_ymm_backward_bfs(
    function_count: usize,
    direct_callee_offsets: &[usize],
    direct_callee_targets: &[usize],
    may_dirty_ymm: &mut [bool],
) {
    let mut caller_offsets = vec![0usize; function_count + 1];
    for &callee in direct_callee_targets {
        caller_offsets[callee + 1] += 1;
    }
    for fn_index in 0..function_count {
        caller_offsets[fn_index + 1] += caller_offsets[fn_index];
    }
    let mut caller_targets = vec![0usize; direct_callee_targets.len()];
    let mut write_cursors = caller_offsets[..function_count].to_vec();
    for caller in 0..function_count {
        for &callee in
            &direct_callee_targets[direct_callee_offsets[caller]..direct_callee_offsets[caller + 1]]
        {
            let write_position = write_cursors[callee];
            caller_targets[write_position] = caller;
            write_cursors[callee] = write_position + 1;
        }
    }

    let mut worklist: Vec<usize> = (0..function_count)
        .filter(|&fn_index| may_dirty_ymm[fn_index])
        .collect();
    while let Some(dirty_callee) = worklist.pop() {
        for &caller in
            &caller_targets[caller_offsets[dirty_callee]..caller_offsets[dirty_callee + 1]]
        {
            if !may_dirty_ymm[caller] {
                may_dirty_ymm[caller] = true;
                worklist.push(caller);
            }
        }
    }
}

/// O(F + E) forward BFS over CSR tail-call edges: marks every function
/// transitively tail-called from a foreign-returning root.
pub(super) fn propagate_foreign_returns_forward_bfs(
    function_count: usize,
    tail_callee_offsets: &[usize],
    tail_callee_targets: &[usize],
    returns_to_foreign: &mut [bool],
) {
    let mut worklist: Vec<usize> = (0..function_count)
        .filter(|&fn_index| returns_to_foreign[fn_index])
        .collect();
    while let Some(caller) = worklist.pop() {
        for &callee in
            &tail_callee_targets[tail_callee_offsets[caller]..tail_callee_offsets[caller + 1]]
        {
            if !returns_to_foreign[callee] {
                returns_to_foreign[callee] = true;
                worklist.push(callee);
            }
        }
    }
}
