// Function-wide `FLOAT64` residency analysis and CSR use propagation for scalar IEEE-754 floats.

use super::{
    MAX_FLOAT64_BLOCK_PARAMS_AARCH64, MAX_FLOAT64_BLOCK_PARAMS_WIN64,
    MAX_FLOAT64_BLOCK_PARAMS_X86_64, MAX_FLOAT64_ENTRY_PARAMS_AARCH64,
    MAX_FLOAT64_ENTRY_PARAMS_WIN64, MAX_FLOAT64_ENTRY_PARAMS_X86_64,
    MAX_FLOAT64_INTRA_BLOCK_AARCH64, MAX_FLOAT64_INTRA_BLOCK_WIN64, MAX_FLOAT64_INTRA_BLOCK_X86_64,
    SupportedFloatOp, call_uses_value_only_as_register_float_arg, classify_supported_float_op,
    is_register_float_placement, is_scalar_ieee_float,
};
use crate::instruction_selection::selection::value_transport::{
    RequiredValues, is_dead_elidable_scalar,
};
use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstructionKind, LegalizedScalarTerminator,
};
use semantic_vocabulary::ValueId;

pub(super) fn function_clobbers_all_xmm(
    source: &LegalizedScalarFunction,
    target: target::NativeTarget,
) -> bool {
    let win64 = target.object_format == target::ObjectFormat::Coff;
    source.blocks.iter().any(|block| {
        block.terminator.cleanup_calls().next().is_some()
            || matches!(
                block.terminator,
                LegalizedScalarTerminator::InvokeNoNormal { .. }
                    | LegalizedScalarTerminator::ExternalCompletion { .. }
            )
            || block.instructions.iter().any(|instruction| {
                matches!(
                    &instruction.kind,
                    LegalizedScalarInstructionKind::Call(call)
                        if !win64
                            || call.call_plan.policy
                                != calling_conventions::CallingPolicy::MicrosoftX64
                ) || matches!(
                    instruction.kind,
                    LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                        if !win64
                ) || matches!(
                    instruction.kind,
                    LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                        | LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                        | LegalizedScalarInstructionKind::RegisterAccess { .. }
                )
            })
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Float64Origin {
    BlockParam { block_index: u32 },
    EntryParam,
    IntraBlock { block_index: u32, def_index: u32 },
}

pub(super) fn analyze_float64_values(
    source: &LegalizedScalarFunction,
    target: target::NativeTarget,
    required_values: &RequiredValues,
    pinned_values: &[ValueId],
    allow_entry_params: bool,
    returns_register_float: bool,
    vec_only_values: &[ValueId],
    entry_vec_only_values: &[ValueId],
) -> Vec<ValueId> {
    struct Float64Candidate {
        value: ValueId,
        origin: Float64Origin,
        last_use_index: u32,
        used_in_other_block: bool,
        has_fp_use: bool,
        unsupported: bool,
    }

    if source.blocks.len() >= u32::MAX as usize {
        return Vec::new();
    }

    let mut candidates: Vec<Float64Candidate> = Vec::new();
    if allow_entry_params {
        for parameter in &source.parameters {
            if required_values.contains(&parameter.value)
                && is_scalar_ieee_float(parameter.scalar_type)
                && is_register_float_placement(&parameter.placement)
                && entry_vec_only_values
                    .binary_search(&parameter.value)
                    .is_err()
            {
                candidates.push(Float64Candidate {
                    value: parameter.value,
                    origin: Float64Origin::EntryParam,
                    last_use_index: 0,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
    }
    for (block_index, block) in source.blocks.iter().enumerate() {
        let block_u32 = block_index as u32;
        if block.instructions.len() >= u32::MAX as usize {
            return Vec::new();
        }
        for parameter in &block.parameters {
            if required_values.contains(&parameter.value)
                && is_scalar_ieee_float(parameter.scalar_type)
            {
                candidates.push(Float64Candidate {
                    value: parameter.value,
                    origin: Float64Origin::BlockParam {
                        block_index: block_u32,
                    },
                    last_use_index: 0,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
        for (def_index, instruction) in block.instructions.iter().enumerate() {
            let def_u32 = def_index as u32;
            let is_fp_candidate = matches!(
                classify_supported_float_op(instruction, target),
                Some(SupportedFloatOp::Binary | SupportedFloatOp::Unary)
            );
            let is_call_candidate = matches!(
                &instruction.kind,
                LegalizedScalarInstructionKind::Call(call)
                    if call.structural_result.is_none()
                        && call
                            .result_placement
                            .as_ref()
                            .is_some_and(is_register_float_placement)
            );
            if (is_fp_candidate || is_call_candidate)
                && let Some(result) = instruction.result
                && required_values.contains(&result.value)
                && is_scalar_ieee_float(result.scalar_type)
                && vec_only_values.binary_search(&result.value).is_err()
            {
                candidates.push(Float64Candidate {
                    value: result.value,
                    origin: Float64Origin::IntraBlock {
                        block_index: block_u32,
                        def_index: def_u32,
                    },
                    last_use_index: def_u32,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
    }
    if candidates.is_empty() || candidates.len() >= u32::MAX as usize {
        return Vec::new();
    }
    if !candidates.is_sorted_by_key(|candidate| candidate.value) {
        candidates.sort_unstable_by_key(|candidate| candidate.value);
    }

    for value in pinned_values {
        if let Ok(slot) = candidates.binary_search_by_key(value, |candidate| candidate.value) {
            candidates[slot].unsupported = true;
        }
    }

    let mut binding_edges: Vec<(usize, usize)> = Vec::new();
    for (block_index, block) in source.blocks.iter().enumerate() {
        let block_u32 = block_index as u32;
        let block_len = block.instructions.len();
        for (index, instruction) in block.instructions.iter().enumerate() {
            if is_dead_elidable_scalar(instruction, required_values) {
                continue;
            }
            let inst_u32 = index as u32;
            let is_supported_fp = classify_supported_float_op(instruction, target).is_some();
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let call_ref = match &instruction.kind {
                LegalizedScalarInstructionKind::Call(call) => Some(call),
                _ => None,
            };
            let is_supported_float_store = matches!(
                instruction.kind,
                LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
            );
            let is_supported_gpr_store = matches!(
                instruction.kind,
                LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
            );
            instruction.visit_scalar_operands(|value| {
                let Ok(slot) = candidates.binary_search_by_key(&value, |candidate| candidate.value)
                else {
                    return;
                };
                let candidate = &mut candidates[slot];
                let valid_fp_use = is_supported_fp
                    || is_supported_float_store
                    || call_ref.is_some_and(|call| {
                        call_uses_value_only_as_register_float_arg(call, value)
                    });
                if valid_fp_use {
                    candidate.has_fp_use = true;
                } else if !is_supported_gpr_store {
                    candidate.unsupported = true;
                }
                if let Float64Origin::IntraBlock {
                    block_index: def_block,
                    ..
                } = candidate.origin
                {
                    if def_block == block_u32 {
                        if inst_u32 > candidate.last_use_index {
                            candidate.last_use_index = inst_u32;
                        }
                    } else {
                        candidate.used_in_other_block = true;
                    }
                }
            });
        }

        let mark_unsupported = |candidates: &mut [Float64Candidate], value: ValueId| {
            if let Ok(slot) = candidates.binary_search_by_key(&value, |candidate| candidate.value) {
                candidates[slot].unsupported = true;
            }
        };
        let mut handle_successor =
            |successor: &legalized_operations::LegalizedScalarSuccessor,
             candidates: &mut [Float64Candidate]| {
                for (_, call) in successor.cleanup_calls.iter() {
                    super::super::integer_arithmetic::visit_call_values(call, &mut |value| {
                        mark_unsupported(candidates, value);
                    });
                }
                for binding in &successor.structural_bindings {
                    super::super::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut |value| mark_unsupported(candidates, value),
                    );
                    for index in binding.indices.iter() {
                        mark_unsupported(candidates, index.operand.value);
                    }
                }
                for binding in &successor.bindings {
                    if !required_values.contains(&binding.parameter) {
                        continue;
                    }
                    let Ok(arg_slot) = candidates
                        .binary_search_by_key(&binding.argument, |candidate| candidate.value)
                    else {
                        continue;
                    };
                    if let Float64Origin::IntraBlock {
                        block_index: def_block,
                        ..
                    } = candidates[arg_slot].origin
                    {
                        if def_block == block_u32 {
                            if block_len > 0 {
                                candidates[arg_slot].last_use_index = (block_len - 1) as u32;
                            }
                        } else {
                            candidates[arg_slot].used_in_other_block = true;
                        }
                    }
                    if let Ok(param_slot) = candidates
                        .binary_search_by_key(&binding.parameter, |candidate| candidate.value)
                    {
                        binding_edges.push((arg_slot, param_slot));
                    }
                }
            };
        match &block.terminator {
            LegalizedScalarTerminator::Return(returned) if returns_register_float => {
                if let legalized_operations::LegalizedScalarReturnValue::Value {
                    value,
                    scalar_type,
                } = returned.value
                    && is_scalar_ieee_float(scalar_type)
                    && let Ok(slot) =
                        candidates.binary_search_by_key(&value, |candidate| candidate.value)
                {
                    candidates[slot].has_fp_use = true;
                    if let Float64Origin::IntraBlock {
                        block_index: def_block,
                        ..
                    } = candidates[slot].origin
                    {
                        if def_block == block_u32 {
                            if block_len > 0 {
                                candidates[slot].last_use_index = (block_len - 1) as u32;
                            }
                        } else {
                            candidates[slot].used_in_other_block = true;
                        }
                    }
                } else {
                    visit_terminator_live_values(&block.terminator, required_values, |value| {
                        mark_unsupported(&mut candidates, value);
                    });
                }
            }
            LegalizedScalarTerminator::Jump { successor, .. } => {
                handle_successor(successor, &mut candidates);
            }
            LegalizedScalarTerminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                mark_unsupported(&mut candidates, *condition);
                handle_successor(when_true, &mut candidates);
                handle_successor(when_false, &mut candidates);
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::InvokeNoNormal { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::StructuralCase { .. }
            | LegalizedScalarTerminator::Return(_)
            | LegalizedScalarTerminator::ReturnCleanup { .. } => {
                visit_terminator_live_values(&block.terminator, required_values, |value| {
                    mark_unsupported(&mut candidates, value);
                });
            }
        }
    }

    // Propagate FP-native usage backward across block-parameter bindings in
    // O(C + E) via flat CSR reverse adjacency + worklist BFS so call results or
    // computed floats feeding FP-resident loop parameters stay in `FLOAT64`
    // across the backedge.
    if !binding_edges.is_empty()
        && candidates
            .iter()
            .any(|candidate| !candidate.unsupported && candidate.has_fp_use)
    {
        propagate_float64_fp_uses_csr(
            &binding_edges,
            &mut candidates,
            |candidate| candidate.unsupported,
            |candidate| candidate.has_fp_use,
            |candidate| candidate.has_fp_use = true,
        );
    }

    let (max_block_params, max_intra_block, max_entry_params) = match target.architecture {
        target::Architecture::X86_64 if target.object_format == target::ObjectFormat::Coff => (
            MAX_FLOAT64_BLOCK_PARAMS_WIN64,
            MAX_FLOAT64_INTRA_BLOCK_WIN64,
            MAX_FLOAT64_ENTRY_PARAMS_WIN64,
        ),
        target::Architecture::X86_64 => (
            MAX_FLOAT64_BLOCK_PARAMS_X86_64,
            MAX_FLOAT64_INTRA_BLOCK_X86_64,
            MAX_FLOAT64_ENTRY_PARAMS_X86_64,
        ),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => (
            MAX_FLOAT64_BLOCK_PARAMS_AARCH64,
            MAX_FLOAT64_INTRA_BLOCK_AARCH64,
            MAX_FLOAT64_ENTRY_PARAMS_AARCH64,
        ),
    };
    let max_block_params_u8 = u8::try_from(max_block_params).unwrap_or(u8::MAX);
    let max_intra_block_u8 = u8::try_from(max_intra_block).unwrap_or(u8::MAX);
    let mut selected = Vec::new();
    let mut block_param_counts: Vec<u8> = Vec::new();
    let mut entry_count = 0usize;
    let mut intra_by_block: Vec<(u32, u32, u32)> = Vec::new();

    for (slot, candidate) in candidates.iter().enumerate() {
        if candidate.unsupported || !candidate.has_fp_use {
            continue;
        }
        match candidate.origin {
            Float64Origin::BlockParam { block_index } => {
                if block_param_counts.is_empty() {
                    block_param_counts.resize(source.blocks.len(), 0);
                }
                let block_idx = block_index as usize;
                if block_param_counts[block_idx] < max_block_params_u8 {
                    block_param_counts[block_idx] += 1;
                    selected.push(candidate.value);
                }
            }
            Float64Origin::EntryParam => {
                if entry_count < max_entry_params {
                    entry_count += 1;
                    selected.push(candidate.value);
                }
            }
            Float64Origin::IntraBlock {
                block_index,
                def_index,
            } => {
                if !candidate.used_in_other_block {
                    intra_by_block.push((block_index, def_index, slot as u32));
                }
            }
        }
    }

    if !intra_by_block.is_empty() {
        if !intra_by_block.is_sorted_by_key(|&(block_index, def_index, _)| (block_index, def_index))
        {
            intra_by_block
                .sort_unstable_by_key(|&(block_index, def_index, _)| (block_index, def_index));
        }
        let mut pressure: Vec<u8> = Vec::new();
        let mut run_start = 0usize;
        while run_start < intra_by_block.len() {
            let block_u32 = intra_by_block[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < intra_by_block.len() && intra_by_block[run_end].0 == block_u32 {
                run_end += 1;
            }
            let block_len = source.blocks[block_u32 as usize].instructions.len();
            if run_end - run_start <= max_intra_block {
                for &(_, def_u32, slot) in &intra_by_block[run_start..run_end] {
                    let candidate = &candidates[slot as usize];
                    let def_index = def_u32 as usize;
                    let end = (candidate.last_use_index as usize).min(block_len.saturating_sub(1));
                    if def_index <= end {
                        selected.push(candidate.value);
                    }
                }
            } else {
                pressure.clear();
                pressure.resize(block_len, 0);
                for &(_, def_u32, slot) in &intra_by_block[run_start..run_end] {
                    let candidate = &candidates[slot as usize];
                    let def_index = def_u32 as usize;
                    let end = (candidate.last_use_index as usize).min(block_len.saturating_sub(1));
                    if def_index <= end
                        && pressure[def_index..=end]
                            .iter()
                            .all(|&count| count < max_intra_block_u8)
                    {
                        for count in &mut pressure[def_index..=end] {
                            *count += 1;
                        }
                        selected.push(candidate.value);
                    }
                }
            }
            run_start = run_end;
        }
    }

    if !selected.is_sorted() {
        selected.sort_unstable();
    }
    selected
}

pub(super) fn visit_terminator_live_values(
    terminator: &LegalizedScalarTerminator,
    required_values: &RequiredValues,
    mut visit: impl FnMut(ValueId),
) {
    for (_, call) in terminator.cleanup_calls() {
        super::super::integer_arithmetic::visit_call_values(call, &mut visit);
    }
    fn visit_successor(
        successor: &legalized_operations::LegalizedScalarSuccessor,
        required_values: &RequiredValues,
        mut visit: impl FnMut(ValueId),
    ) {
        for binding in &successor.bindings {
            if required_values.contains(&binding.parameter) {
                visit(binding.argument);
            }
        }
        for binding in &successor.structural_bindings {
            for segment in &binding.semantic.argument.path {
                if let Some((index, _)) = segment.runtime_index() {
                    visit(index);
                }
            }
            for index in binding.indices.iter() {
                visit(index.operand.value);
            }
        }
    }
    match terminator {
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            super::super::integer_arithmetic::visit_call_values(call, &mut visit);
        }
        LegalizedScalarTerminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments.iter() {
                visit(argument.source.source_value());
            }
            for argument in structural_arguments.iter() {
                super::super::integer_arithmetic::visit_path_runtime_indices(
                    &argument.path,
                    &mut visit,
                );
            }
        }
        LegalizedScalarTerminator::Return(returned)
        | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
            if let legalized_operations::LegalizedScalarReturnValue::Value { value, .. } =
                returned.value
            {
                visit(value);
            }
        }
        LegalizedScalarTerminator::Jump { successor, .. } => {
            visit_successor(successor, required_values, &mut visit)
        }
        LegalizedScalarTerminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit_successor(when_true, required_values, &mut visit);
            visit_successor(when_false, required_values, &mut visit);
        }
        LegalizedScalarTerminator::StructuralCase {
            path,
            cases,
            indices,
            ..
        } => {
            super::super::integer_arithmetic::visit_path_runtime_indices(path, &mut visit);
            for index in indices.iter() {
                visit(index.operand.value);
            }
            for case in cases.iter() {
                for binding in case.structural_bindings.iter() {
                    super::super::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut visit,
                    );
                    for index in binding.indices.iter() {
                        visit(index.operand.value);
                    }
                }
            }
        }
        LegalizedScalarTerminator::EliminateEmpty { path, .. } => {
            super::super::integer_arithmetic::visit_path_runtime_indices(path, &mut visit);
        }
        LegalizedScalarTerminator::Crash { .. } => {}
        LegalizedScalarTerminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for &value in operands.iter() {
                visit(value);
            }
            if let Some(regs) = restored_registers {
                super::super::integer_arithmetic::visit_path_runtime_indices(
                    &regs.path, &mut visit,
                );
                for index in regs.indices.iter() {
                    visit(index.operand.value);
                }
            }
        }
    }
}

pub(super) fn propagate_float64_fp_uses_csr<T>(
    binding_edges: &[(usize, usize)],
    candidates: &mut [T],
    is_unsupported: impl Fn(&T) -> bool,
    has_fp_use: impl Fn(&T) -> bool,
    mark_fp_use: impl Fn(&mut T),
) {
    let candidate_count = candidates.len();
    let mut reverse_offsets = vec![0usize; candidate_count + 1];
    let mut valid_edge_count = 0usize;
    for &(arg_slot, param_slot) in binding_edges {
        if !is_unsupported(&candidates[arg_slot]) && !is_unsupported(&candidates[param_slot]) {
            reverse_offsets[param_slot + 1] += 1;
            valid_edge_count += 1;
        }
    }
    if valid_edge_count == 0 {
        return;
    }
    for candidate_index in 0..candidate_count {
        reverse_offsets[candidate_index + 1] += reverse_offsets[candidate_index];
    }
    // Scatter directly using `reverse_offsets[param_slot]` as write cursors, then
    // shift right by one to restore CSR bucket bounds without a separate cursor vec.
    let mut reverse_arguments = vec![0usize; valid_edge_count];
    for &(arg_slot, param_slot) in binding_edges {
        if !is_unsupported(&candidates[arg_slot]) && !is_unsupported(&candidates[param_slot]) {
            let write_slot = reverse_offsets[param_slot];
            reverse_arguments[write_slot] = arg_slot;
            reverse_offsets[param_slot] = write_slot + 1;
        }
    }
    reverse_offsets.copy_within(0..candidate_count, 1);
    reverse_offsets[0] = 0;
    let mut worklist = Vec::new();
    for (candidate_index, candidate) in candidates.iter().enumerate() {
        if !is_unsupported(candidate) && has_fp_use(candidate) {
            worklist.push(candidate_index);
        }
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let param_slot = worklist[head_index];
        head_index += 1;
        for &arg_slot in
            &reverse_arguments[reverse_offsets[param_slot]..reverse_offsets[param_slot + 1]]
        {
            if !has_fp_use(&candidates[arg_slot]) {
                mark_fp_use(&mut candidates[arg_slot]);
                worklist.push(arg_slot);
            }
        }
    }
}
