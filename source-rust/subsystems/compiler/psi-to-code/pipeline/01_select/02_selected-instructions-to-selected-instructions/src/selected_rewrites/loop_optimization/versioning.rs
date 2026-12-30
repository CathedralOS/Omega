// Automatic runtime loop versioning emitter (`SelectedLoopVersioning`).
//
// When `plan_loop_versioning` returns `VersioningDispatchPlan::RuntimeVersioned`,
// we emit an outer runtime `CpuFeatureProbe(feature)` + optional trip-count
// break-even guard between `preheader` and the widened 256-bit steady-state
// loop (`wide_guard -> wide_body -> wide_guard -> orig_header`):
//
//   preheader -> [trip_bound -> trip_rem] -> version_probe -> wide_guard -> wide_body
//                       |            |              |              |
//                       +------------+--------------+--------------+--> orig_header (baseline 128b + cleanup tail)
//
// Soundness guarantee:
// - The non-AVX2 path (`when_zero`) and below-break-even path jump directly to
//   `orig_header` without executing any AVX/YMM instruction.
// - The AVX2 path falls through `wide_guard -> orig_header` to share the exact
//   0..1 iteration 128-bit cleanup tail.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{
    RegisterOperation, SelectedBlock, SelectedBlockId, SelectedConstraintKeys, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor, SelectedTerminator,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use target::CpuFeature;

use super::cleanup;
use super::counted_loop::{CountedVectorLoop, LoopBound, block_index};
use super::widening::WideningPlan;

fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

/// Emit a runtime-versioned 256-bit loop guarded by `CpuFeatureProbe(feature)`
/// and a trip-count break-even threshold (`minimum_groups` wide iterations),
/// sharing the original 128-bit loop as both the non-AVX2 fallback and the
/// exact odd-count cleanup tail.
pub(crate) fn emit_runtime_versioned_loop(
    function: &mut SelectedFunction,
    candidate: &CountedVectorLoop,
    plan: &WideningPlan,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    feature: CpuFeature,
    minimum_groups: u64,
) -> bool {
    let Some(probe_key) = keys.cpu_feature_probe else {
        return false;
    };
    let Some(probe_row) = environment.constraint(probe_key) else {
        return false;
    };
    let Some(probe_class) = probe_row.operands.first().map(|operand| operand.class) else {
        return false;
    };
    let Some(wide_step) = candidate.step.checked_mul(2) else {
        return false;
    };
    let Some(min_span) = minimum_groups.checked_mul(wide_step) else {
        return false;
    };

    // Snapshot preheader jump edge template before `emit_widened_loop_returning_guard`
    // redirects `preheader -> wide_guard_id`.
    let Some(preheader_index) = block_index(function, candidate.preheader_block) else {
        return false;
    };
    let Some(header_index) = block_index(function, candidate.header_block) else {
        return false;
    };
    let header_origin = function.blocks[header_index].origin;
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader_index].terminator
    else {
        return false;
    };
    let edge_template = successor.clone();

    let Some(wide_guard_id) =
        cleanup::emit_widened_loop_returning_guard(function, candidate, plan, environment, keys)
    else {
        return false;
    };

    let edge_to = |block: SelectedBlockId| SelectedSuccessor {
        block,
        ..edge_template.clone()
    };

    let mut next_inst = function
        .instructions_and_terminators()
        .map(|instruction| instruction.id.0)
        .max()
        .unwrap_or(0)
        + 1;
    let mut next_block = function
        .blocks
        .iter()
        .map(|block| block.id.0)
        .max()
        .unwrap_or(0)
        + 1;

    // 1. Build `version_probe` block: `r = CpuFeatureProbe(feature); CompareI64Zero(r);
    //    when_nonzero -> wide_guard_id, when_zero -> candidate.header_block`.
    let probe_block_id = SelectedBlockId(next_block);
    next_block += 1;

    let probe_inst_id = SelectedInstructionId(next_inst);
    let probe_vreg = push_vreg(function, probe_class, probe_inst_id, 0);
    let Some(probe_inst) = build_inst(
        &mut next_inst,
        SelectedInstructionKind::RegisterAccess {
            operation: RegisterOperation::CpuFeatureProbe(feature),
        },
        probe_key,
        &[probe_vreg],
        environment,
    ) else {
        return false;
    };
    let Some(cmp_probe) = build_inst(
        &mut next_inst,
        SelectedInstructionKind::CompareI64Zero,
        keys.compare_i64_zero,
        &[probe_vreg],
        environment,
    ) else {
        return false;
    };
    let Some(br_probe) = build_inst(
        &mut next_inst,
        SelectedInstructionKind::ConditionalBranchNonZero,
        keys.conditional_branch,
        &[],
        environment,
    ) else {
        return false;
    };
    let probe_block = SelectedBlock {
        id: probe_block_id,
        origin: header_origin,
        instructions: vec![probe_inst, cmp_probe],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: br_probe,
            when_nonzero: edge_to(wide_guard_id),
            when_zero: edge_to(candidate.header_block),
        },
    };

    // 2. For runtime bounds with `minimum_groups > 1`, interpose an overflow-free
    //    break-even trip-count guard ahead of `probe_block` so short loops skip even
    //    the feature probe and enter `candidate.header_block` directly.
    let entry_target = match candidate.bound {
        LoopBound::Runtime(limit_reg) if minimum_groups > 1 => {
            let trip_bound_id = SelectedBlockId(next_block);
            next_block += 1;
            let trip_rem_id = SelectedBlockId(next_block);

            let Some(cmp_bound) = build_inst(
                &mut next_inst,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[candidate.induction_variable, limit_reg],
                environment,
            ) else {
                return false;
            };
            let Some(br_bound) = build_inst(
                &mut next_inst,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
            ) else {
                return false;
            };
            let trip_bound_block = SelectedBlock {
                id: trip_bound_id,
                origin: header_origin,
                instructions: vec![cmp_bound],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: br_bound,
                    when_less: edge_to(trip_rem_id),
                    when_not_less: edge_to(candidate.header_block),
                },
            };

            let Some(sub_row) = environment.constraint(keys.subtract_i64) else {
                return false;
            };
            let Some(rem_class) = sub_row.operands.get(2).map(|operand| operand.class) else {
                return false;
            };
            let sub_inst_id = SelectedInstructionId(next_inst);
            let rem_vreg = push_vreg(function, rem_class, sub_inst_id, 2);
            let Some(sub_inst) = build_inst(
                &mut next_inst,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.subtract_i64,
                &[limit_reg, candidate.induction_variable, rem_vreg],
                environment,
            ) else {
                return false;
            };
            let Some(cmp_rem) = build_inst(
                &mut next_inst,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(min_span),
                },
                keys.compare_i64_immediate,
                &[rem_vreg],
                environment,
            ) else {
                return false;
            };
            let Some(br_rem) = build_inst(
                &mut next_inst,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
            ) else {
                return false;
            };
            let trip_rem_block = SelectedBlock {
                id: trip_rem_id,
                origin: header_origin,
                instructions: vec![sub_inst, cmp_rem],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: br_rem,
                    when_less: edge_to(candidate.header_block),
                    when_not_less: edge_to(probe_block_id),
                },
            };

            function.blocks.push(trip_bound_block);
            function.blocks.push(trip_rem_block);
            trip_bound_id
        }
        LoopBound::Runtime(_) | LoopBound::Constant(_) => probe_block_id,
    };

    function.blocks.push(probe_block);

    // 3. Redirect preheader to the versioning entry block.
    let Some(preheader_index) = block_index(function, candidate.preheader_block) else {
        return false;
    };
    let SelectedTerminator::Jump { successor, .. } =
        &mut function.blocks[preheader_index].terminator
    else {
        return false;
    };
    successor.block = entry_target;
    true
}

fn push_vreg(
    function: &mut SelectedFunction,
    class: register_model::RegisterClassId,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let id = VirtualRegisterId(contracts.virtual_registers.len() as u32);
    contracts.virtual_registers.push(VirtualRegister {
        id,
        class,
        scalar_type: u64_scalar_type(),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn build_inst(
    next_id: &mut u32,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    registers: &[VirtualRegisterId],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<SelectedInstruction> {
    let row = environment.constraint(constraint)?;
    if row.operands.len() != registers.len() {
        return None;
    }
    let id = SelectedInstructionId(*next_id);
    *next_id += 1;
    let operands = row
        .operands
        .iter()
        .zip(registers.iter().copied())
        .enumerate()
        .map(|(index, (row_op, virtual_register))| SelectedOperand {
            operand: index as u16,
            virtual_register,
            access: row_op.access,
            class: row_op.class,
            fixed_view: row_op.fixed_view,
            tied_to: row_op.tied_to,
            early_clobber: row_op.early_clobber,
        })
        .collect();
    Some(SelectedInstruction {
        id,
        kind,
        constraint,
        operands,
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    })
}
