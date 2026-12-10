/*
  Wave 2 — Acyclic E-Graph (`aegraph`) + Sethi-Ullman Register-Pressure-Aware DP
  over pure basic-block expression DAGs in `02_selected-instructions-to-selected-instructions`.

  Pipeline role:
  - Runs on virtual-register selected instructions (after target ISA selection,
    before physical register allocation) for AArch64 and x86-64.
  - Partitions each basic block into maximal pure, side-effect-free, non-trapping
    64-bit scalar expression regions separated by barriers (memory accesses,
    calls, branches, traps, flag-defining/flag-reading ops, multi-def or
    fixed/tied operand instructions, and boundary settlements).
  - Builds a flat-arena acyclic e-graph (`egraph.rs`), seeds Stage-03
    `ProvedValueRanges` intervals for 64-bit single-def entry parameters and
    single-def constant definitions, runs target-aware algebraic and
    strength-reduction saturation (`rewrites.rs`), and extracts the globally
    minimum-cost schedule via bottom-up Sethi-Ullman register-pressure-aware DP
    (`dp_extract.rs`).
  - Re-emits a pure region only when the extracted plan strictly lowers total
    cost (cycles + spill penalty), instruction count, or peak register pressure,
    preserving provenance and all `SelectedInstructionPlan` invariants.
*/

pub(crate) mod dp_extract;
pub(crate) mod egraph;
pub(crate) mod rewrites;

use operation_evidence::value_ranges::MachineValueRanges;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterUnitId,
};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::Architecture;

use self::dp_extract::{DpExtraction, TargetCostModel};
use self::egraph::{AeGraph, EClassId, ENode};
use self::rewrites::TargetRewriteCaps;

const MAX_SATURATION_ITERS: usize = 3;

/// Optimizes pure basic-block expression DAGs in `function` using the acyclic
/// e-graph and Sethi-Ullman register-pressure-aware DP extractor.
///
/// Returns `true` if any basic block was rewritten.
pub(crate) fn optimize_function_aegraph(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<&MachineValueRanges>,
) -> bool {
    let arch = environment.physical().model().architecture;
    if !matches!(arch, Architecture::Aarch64 | Architecture::X86_64) {
        return false;
    }
    let model = TargetCostModel::for_architecture(arch);
    optimize_function_aegraph_with_model(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        &model,
    )
}

/// Variant taking an explicit [`TargetCostModel`] (used by unit tests to test
/// configurable register budgets and spill penalties).
pub(crate) fn optimize_function_aegraph_with_model(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<&MachineValueRanges>,
    model: &TargetCostModel,
) -> bool {
    let arch = model.arch;
    if !matches!(arch, Architecture::Aarch64 | Architecture::X86_64) {
        return false;
    }
    let Some(emit_rows) = EmitRows::resolve(environment, keys, arch) else {
        return false;
    };

    let vreg_cap = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    if vreg_cap == 0 {
        return false;
    }

    // Dense per-vreg tables (zero HashMap/BTreeMap).
    let mut def_count = vec![0u32; vreg_cap];
    let mut is_gpr64 = vec![false; vreg_cap];
    let mut known_consts: Vec<Option<u64>> = vec![None; vreg_cap];
    let mut entry_ranges: Vec<Option<operation_evidence::value_ranges::ValueRange>> =
        vec![None; vreg_cap];

    for vr in &function.virtual_registers {
        let idx = vr.id.0 as usize;
        is_gpr64[idx] = vr.class == gpr64_class;
        if vr.entry_fixed_view.is_some()
            || matches!(
                vr.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. }
            )
        {
            def_count[idx] = def_count[idx].saturating_add(1);
        }
        if let Some(ranges) = proved_value_ranges
            && let VirtualRegisterOrigin::EntryParameter { source_value, .. } = vr.origin
            && matches!(
                vr.scalar_type,
                ScalarType::Integer(int) if int.bits() == Some(64)
            )
            && let Some(r) = ranges.parameter(source_value)
        {
            entry_ranges[idx] = Some(r);
        }
    }

    let mut total_uses = vec![0u32; vreg_cap];
    let mut next_inst_id = 0u32;

    for block in &function.blocks {
        for inst in &block.instructions {
            next_inst_id = next_inst_id.max(inst.id.0.saturating_add(1));
            for op in &inst.operands {
                let idx = op.virtual_register.0 as usize;
                if idx >= vreg_cap {
                    continue;
                }
                if op.access.writes() {
                    def_count[idx] = def_count[idx].saturating_add(1);
                }
                if op.access.reads() {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && let Some(c) = integer_value_to_u64(value)
            {
                let idx = inst.operands[0].virtual_register.0 as usize;
                if idx < vreg_cap {
                    known_consts[idx] = Some(c);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        next_inst_id = next_inst_id.max(term.id.0.saturating_add(1));
        for op in &term.operands {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap {
                if op.access.writes() {
                    def_count[idx] = def_count[idx].saturating_add(1);
                }
                if op.access.reads() {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, r| {
                let idx = r.0 as usize;
                if idx < vreg_cap {
                    match role {
                        EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                            def_count[idx] = def_count[idx].saturating_add(1);
                        }
                        EdgeRegister::Argument
                        | EdgeRegister::Case
                        | EdgeRegister::Structural => {
                            total_uses[idx] = total_uses[idx].saturating_add(1);
                        }
                    }
                }
            });
        }
    }

    // Clear constant/range facts for any multi-def virtual register.
    for idx in 0..vreg_cap {
        if def_count[idx] != 1 {
            known_consts[idx] = None;
            entry_ranges[idx] = None;
        }
    }

    // Sorted barrier instruction IDs from memory_accesses & boundary_settlements.
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    mem_inst_ids.sort_unstable();

    let mut settlement_inst_ids: Vec<SelectedInstructionId> = Vec::new();
    for bs in &function.boundary_settlements {
        // BoundarySettlements reference block instruction indices; if a block has
        // boundary settlements we conservatively skip rewriting that block so
        // instruction-index references stay exact.
        let _ = bs;
    }
    let has_settlements = !function.boundary_settlements.is_empty();
    let _ = &mut settlement_inst_ids;

    let mut next_vreg_id = vreg_cap as u32;
    let mut new_scratch_vregs: Vec<VirtualRegister> = Vec::new();
    let mut any_changed = false;

    for block_idx in 0..function.blocks.len() {
        if has_settlements
            && function
                .boundary_settlements
                .iter()
                .any(|bs| bs.block == function.blocks[block_idx].id)
        {
            continue;
        }
        let block_len = function.blocks[block_idx].instructions.len();
        if block_len == 0 {
            continue;
        }

        // Backward scan for live implicit condition-flag units at each instruction.
        let flags_live = compute_flags_live(&function.blocks[block_idx]);

        // Partition block into maximal pure regions separated by barriers.
        let mut new_block_insts: Vec<SelectedInstruction> = Vec::with_capacity(block_len);
        let mut block_changed = false;
        let mut i = 0usize;

        while i < block_len {
            if !is_pure_aegraph_inst(
                &function.blocks[block_idx].instructions[i],
                &def_count,
                &is_gpr64,
                &mem_inst_ids,
            ) {
                new_block_insts.push(function.blocks[block_idx].instructions[i].clone());
                i += 1;
                continue;
            }

            let start = i;
            while i < block_len
                && is_pure_aegraph_inst(
                    &function.blocks[block_idx].instructions[i],
                    &def_count,
                    &is_gpr64,
                    &mem_inst_ids,
                )
            {
                i += 1;
            }
            let end = i;

            let region_slice = &function.blocks[block_idx].instructions[start..end];
            let region_flags_live = flags_live[start..end].iter().any(|&live| live);

            if let Some(rewritten) = optimize_pure_region(
                region_slice,
                region_flags_live,
                vreg_cap,
                &total_uses,
                &known_consts,
                &entry_ranges,
                &emit_rows,
                model,
                gpr64_class,
                &mut next_inst_id,
                &mut next_vreg_id,
                &mut new_scratch_vregs,
            ) {
                new_block_insts.extend(rewritten);
                block_changed = true;
            } else {
                new_block_insts.extend(region_slice.iter().cloned());
            }
        }

        if block_changed {
            function.blocks[block_idx].instructions = new_block_insts;
            any_changed = true;
        }
    }

    if any_changed && !new_scratch_vregs.is_empty() {
        std::sync::Arc::make_mut(&mut function.contracts)
            .virtual_registers
            .extend(new_scratch_vregs);
    }
    any_changed
}

/// Computes `flags_live[i] == true` if any implicit register unit (e.g. NZCV /
/// RFLAGS) is read by a later instruction or terminator without being
/// overwritten in between.
fn compute_flags_live(block: &selected_instructions::SelectedBlock) -> Vec<bool> {
    let n = block.instructions.len();
    let mut live_after = vec![false; n];
    let term = terminator_instruction(&block.terminator);
    let mut live_units: Vec<RegisterUnitId> = term.implicit_uses.clone();

    for i in (0..n).rev() {
        live_after[i] = !live_units.is_empty();
        let inst = &block.instructions[i];
        if !live_units.is_empty() {
            live_units.retain(|u| !inst.implicit_defs.contains(u) && !inst.clobbers.contains(u));
        }
        for &u in &inst.implicit_uses {
            if !live_units.contains(&u) {
                live_units.push(u);
            }
        }
    }
    live_after
}

/// Returns `true` iff `inst` is a pure, side-effect-free, non-trapping 64-bit
/// scalar operation eligible for `AeGraph` construction.
fn is_pure_aegraph_inst(
    inst: &SelectedInstruction,
    def_count: &[u32],
    is_gpr64: &[bool],
    mem_inst_ids: &[SelectedInstructionId],
) -> bool {
    if !inst.implicit_uses.is_empty()
        || !inst.implicit_defs.is_empty()
        || !inst.provenance.edges.is_empty()
        || mem_inst_ids.binary_search(&inst.id).is_ok()
    {
        return false;
    }

    // Check operand shape: all uses first, single Def last, all GPR64, untied & unpinned.
    let n_ops = inst.operands.len();
    if n_ops == 0 {
        return false;
    }
    for (idx, op) in inst.operands.iter().enumerate() {
        let v_idx = op.virtual_register.0 as usize;
        if v_idx >= def_count.len() || !is_gpr64[v_idx] {
            return false;
        }
        if op.fixed_view.is_some() || op.tied_to.is_some() {
            return false;
        }
        let expected_access = if idx + 1 == n_ops {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        };
        if op.access != expected_access {
            return false;
        }
    }
    let dst_idx = inst.operands[n_ops - 1].virtual_register.0 as usize;
    if def_count[dst_idx] != 1 {
        return false;
    }

    #[allow(clippy::wildcard_enum_match_arm)]
    // Conservative whitelist of pure, side-effect-free, non-trapping 64-bit
    // scalar ALU forms; all other selected instructions act as barriers.
    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            n_ops == 1 && integer_value_to_u64(value).is_some()
        }
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32 => n_ops == 2,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
        | SelectedInstructionKind::ShiftRightU64Immediate { shift }
        | SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            n_ops == 2 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            n_ops == 2 && (1..=63).contains(&width)
        }
        SelectedInstructionKind::WrappingAddI64Immediate { .. } => n_ops == 2,
        SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            n_ops == 2 && integer_value_to_u64(immediate).is_some_and(|v| v <= 4095)
        }
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::BitwiseAndI64
        | SelectedInstructionKind::BitwiseOrI64
        | SelectedInstructionKind::BitwiseXorI64 => n_ops == 3,
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ShiftedAluI64 { shift, .. } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::MultiplyAddI64 => n_ops == 4,
        _ => false,
    }
}

/// Runs `AeGraph` construction, saturation, Sethi-Ullman DP extraction, and
/// emission for a single maximal pure region. Returns `Some(new_insts)` iff
/// the region was improved.
#[allow(clippy::too_many_arguments)]
fn optimize_pure_region(
    region: &[SelectedInstruction],
    region_flags_live: bool,
    vreg_cap: usize,
    total_uses: &[u32],
    known_consts: &[Option<u64>],
    entry_ranges: &[Option<operation_evidence::value_ranges::ValueRange>],
    emit_rows: &EmitRows<'_>,
    model: &TargetCostModel,
    gpr64_class: RegisterClassId,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    new_scratch_vregs: &mut Vec<VirtualRegister>,
) -> Option<Vec<SelectedInstruction>> {
    // Count uses internal to this region so we know which defs are live-out.
    let mut internal_uses = vec![0u32; vreg_cap];
    let mut defined_in_region = vec![false; vreg_cap];
    for inst in region {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        defined_in_region[dst.0 as usize] = true;
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap {
                internal_uses[idx] = internal_uses[idx].saturating_add(1);
            }
        }
    }

    // Identify live-out roots (defined in region, used outside region).
    let mut live_out_vregs: Vec<(VirtualRegisterId, usize)> = Vec::new();
    for (pos, inst) in region.iter().enumerate() {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        let idx = dst.0 as usize;
        if total_uses[idx] > internal_uses[idx] {
            live_out_vregs.push((dst, pos));
        }
    }
    if live_out_vregs.is_empty() {
        return None;
    }

    // Build AeGraph for this region.
    let mut eg = AeGraph::with_capacity(region.len().saturating_mul(2).max(16));
    let mut vreg_to_class: Vec<Option<EClassId>> = vec![None; vreg_cap];

    let get_or_external = |eg: &mut AeGraph,
                           vreg_to_class: &mut [Option<EClassId>],
                           v: VirtualRegisterId|
     -> EClassId {
        let idx = v.0 as usize;
        if let Some(c) = vreg_to_class[idx] {
            return eg.find(c);
        }
        let c = eg.add(ENode::External(v));
        if let Some(val) = known_consts[idx] {
            eg.add_equivalent(c, ENode::Const(val));
        }
        if let Some(range) = entry_ranges[idx] {
            eg.refine_value_range(c, range);
        }
        let canon = eg.find(c);
        vreg_to_class[idx] = Some(canon);
        canon
    };

    // Baseline cost of the unoptimized region (sum of latencies of instructions
    // currently in the region).
    let mut baseline_cycles: u32 = 0;

    for inst in region {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only instructions admitted by `is_pure_aegraph_inst` enter this loop.
        let class = match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => {
                let c = integer_value_to_u64(value)?;
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(ENode::Const(c)));
                eg.add(ENode::Const(c))
            }
            SelectedInstructionKind::CopyI64 => {
                baseline_cycles = baseline_cycles.saturating_add(1);
                get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Add(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Sub(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Mul(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::AddImm(a, offset);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
                let imm = integer_value_to_u64(immediate)? as u16;
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::SubImm(a, imm);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
                let base =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let index =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::AddShiftedLeft { base, index, shift };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftedAluI64 {
                op,
                shift_kind,
                shift,
            } => {
                let lhs =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::ShiftedAlu {
                    op,
                    dir: shift_kind,
                    lhs,
                    rhs,
                    shift,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::MultiplyAddI64 => {
                let lhs =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, &mut vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::Madd { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShlImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrUImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrSImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::And(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseOrI64 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Or(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseXorI64 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Xor(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseNotI64 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Not(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::AndMask(a, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU8 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU16 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU32 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI8 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI16 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI32 => {
                let a = get_or_external(&mut eg, &mut vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            _ => return None,
        };
        vreg_to_class[dst.0 as usize] = Some(class);
    }

    let caps = emit_rows.rewrite_caps(region_flags_live);
    rewrites::saturate(&mut eg, caps, MAX_SATURATION_ITERS);

    let dp = DpExtraction::solve(&eg, model);
    let root_classes: Vec<EClassId> = live_out_vregs
        .iter()
        .map(|&(v, _)| eg.find_const(vreg_to_class[v.0 as usize].expect("root defined")))
        .collect();
    let schedule = dp.schedule_roots(&eg, &root_classes);

    // Check whether the extracted schedule is strictly better than the original
    // region (fewer cycles, fewer instructions, or lower peak live pressure).
    let mut new_cycles: u32 = 0;
    let mut new_inst_count: usize = 0;
    for &c in &schedule {
        let cost = dp.class_cost(&eg, c)?;
        let node = eg.node(cost.best_node);
        if matches!(node, ENode::External(_)) {
            continue;
        }
        // Verify we can legally emit this node without clobbering live flags.
        if !emit_rows.can_emit_node(node, region_flags_live) {
            return None;
        }
        new_cycles = new_cycles.saturating_add(model.node_latency(node));
        new_inst_count += 1;
    }

    // Account for any CopyI64 needed when a live-out root simplifies to an
    // External vreg or shares an e-class with an earlier live-out root.
    let mut primary_root_for_class: Vec<Option<(VirtualRegisterId, usize)>> =
        vec![None; eg.class_count()];
    let mut extra_copies = 0usize;
    for &(dst_vreg, orig_pos) in &live_out_vregs {
        let rc = eg.find_const(vreg_to_class[dst_vreg.0 as usize]?);
        let cost = dp.class_cost(&eg, rc)?;
        let is_external = matches!(eg.node(cost.best_node), ENode::External(_));
        if is_external {
            // Root simplified to an external vreg -> needs a CopyI64 (0-byte coalesced).
            extra_copies += 1;
        } else if primary_root_for_class[rc.0 as usize].is_none() {
            primary_root_for_class[rc.0 as usize] = Some((dst_vreg, orig_pos));
        } else {
            extra_copies += 1;
        }
    }

    let total_new_insts = new_inst_count + extra_copies;
    let old_peak = region_peak_live_regs(region, vreg_cap, &defined_in_region, &live_out_vregs);
    let new_peak = schedule_peak_live_regs(&eg, &dp, &schedule, &root_classes);

    let strictly_better = new_cycles < baseline_cycles
        || (new_cycles == baseline_cycles && total_new_insts < region.len())
        || (new_cycles == baseline_cycles
            && total_new_insts <= region.len()
            && new_peak < old_peak);

    if !strictly_better {
        return None;
    }

    // Merge provenance from the region's original instructions onto the first
    // emitted instruction for each live-out root so work/obligation provenance
    // is never lost.
    let mut merged_region_prov = SelectedInstructionProvenance::default();
    for inst in region {
        merge_provenance_into(&mut merged_region_prov, &inst.provenance);
    }

    // Emit instructions in Sethi-Ullman schedule order!
    let mut class_vreg: Vec<Option<VirtualRegisterId>> = vec![None; eg.class_count()];
    let mut emitted: Vec<SelectedInstruction> = Vec::with_capacity(total_new_insts);
    let mut attached_merged_prov = false;

    for &c in &schedule {
        let root = eg.find_const(c);
        let cost = dp.class_cost(&eg, root)?;
        let node = eg.node(cost.best_node);
        if let ENode::External(v) = node {
            class_vreg[root.0 as usize] = Some(v);
            continue;
        }

        let (dst_vreg, inst_id, mut prov) =
            if let Some((root_vreg, orig_pos)) = primary_root_for_class[root.0 as usize] {
                let orig = &region[orig_pos];
                (root_vreg, orig.id, orig.provenance.clone())
            } else {
                let id = alloc_inst_id(next_inst_id);
                let v = alloc_scratch_vreg(next_vreg_id, gpr64_class, id, new_scratch_vregs);
                (v, id, SelectedInstructionProvenance::default())
            };

        if !attached_merged_prov {
            merge_provenance_into(&mut prov, &merged_region_prov);
            attached_merged_prov = true;
        }

        let inst = emit_rows.build_instruction(
            node,
            dst_vreg,
            inst_id,
            prov,
            |child| class_vreg[eg.find_const(child).0 as usize],
        )?;
        class_vreg[root.0 as usize] = Some(dst_vreg);
        emitted.push(inst);
    }

    // Emit CopyI64 for any live-out root that simplified to an external vreg
    // or shares its canonical e-class with another live-out root.
    for &(dst_vreg, orig_pos) in &live_out_vregs {
        let rc = eg.find_const(vreg_to_class[dst_vreg.0 as usize]?);
        let src_vreg = class_vreg[rc.0 as usize]?;
        if src_vreg == dst_vreg {
            continue;
        }
        let orig = &region[orig_pos];
        let mut prov = orig.provenance.clone();
        if !attached_merged_prov {
            merge_provenance_into(&mut prov, &merged_region_prov);
            attached_merged_prov = true;
        }
        let copy_inst = emit_rows.build_copy(src_vreg, dst_vreg, orig.id, prov);
        emitted.push(copy_inst);
    }

    Some(emitted)
}

/// Measures peak live registers inside the original instruction sequence of a pure region.
fn region_peak_live_regs(
    region: &[SelectedInstruction],
    vreg_cap: usize,
    defined_in_region: &[bool],
    live_out_vregs: &[(VirtualRegisterId, usize)],
) -> usize {
    let mut rem_uses = vec![0usize; vreg_cap];
    for inst in region {
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap && defined_in_region[idx] {
                rem_uses[idx] += 1;
            }
        }
    }
    for &(v, _) in live_out_vregs {
        rem_uses[v.0 as usize] += 1;
    }
    let mut live = vec![false; vreg_cap];
    let mut cur = 0usize;
    let mut peak = 0usize;
    for inst in region {
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap && live[idx] && rem_uses[idx] > 0 {
                rem_uses[idx] -= 1;
                if rem_uses[idx] == 0 {
                    live[idx] = false;
                    cur -= 1;
                }
            }
        }
        let dst = inst.operands[inst.operands.len() - 1].virtual_register.0 as usize;
        if rem_uses[dst] > 0 && !live[dst] {
            live[dst] = true;
            cur += 1;
            peak = peak.max(cur);
        }
    }
    peak
}

/// Measures peak live registers for non-External nodes in the extracted schedule.
fn schedule_peak_live_regs(
    eg: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let n = eg.class_count();
    let mut is_computed = vec![false; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c)
            && !matches!(eg.node(cost.best_node), ENode::External(_))
        {
            is_computed[eg.find_const(c).0 as usize] = true;
        }
    }
    let mut rem_uses = vec![0usize; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if is_computed[cc.0 as usize] && !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    rem_uses[cc.0 as usize] += 1;
                }
            }
        }
    }
    for &r in roots {
        let rc = eg.find_const(r);
        if is_computed[rc.0 as usize] {
            rem_uses[rc.0 as usize] += 1;
        }
    }
    let mut live = vec![false; n];
    let mut cur = 0usize;
    let mut peak = 0usize;
    for &c in schedule {
        let rc = eg.find_const(c);
        if !is_computed[rc.0 as usize] {
            continue;
        }
        if let Some(cost) = dp.class_cost(eg, rc) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if live[cc.0 as usize] && !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    if rem_uses[cc.0 as usize] > 0 {
                        rem_uses[cc.0 as usize] -= 1;
                        if rem_uses[cc.0 as usize] == 0 {
                            live[cc.0 as usize] = false;
                            cur -= 1;
                        }
                    }
                }
            }
        }
        if rem_uses[rc.0 as usize] > 0 && !live[rc.0 as usize] {
            live[rc.0 as usize] = true;
            cur += 1;
            peak = peak.max(cur);
        }
    }
    peak
}

/// Resolved target constraint rows used when emitting extracted `ENode`s.
struct EmitRows<'env> {
    arch: Architecture,
    mat_key: RegisterConstraintKey,
    mat_row: &'env RegisterInstructionConstraint,
    copy_key: RegisterConstraintKey,
    copy_row: &'env RegisterInstructionConstraint,
    add_key: RegisterConstraintKey,
    add_row: &'env RegisterInstructionConstraint,
    sub_key: RegisterConstraintKey,
    sub_row: &'env RegisterInstructionConstraint,
    mul_key: RegisterConstraintKey,
    mul_row: &'env RegisterInstructionConstraint,
    ext_key: RegisterConstraintKey,
    ext_row: &'env RegisterInstructionConstraint,
    add_imm_key: Option<(RegisterConstraintKey, &'env RegisterInstructionConstraint)>,
    sub_imm_key: Option<(RegisterConstraintKey, &'env RegisterInstructionConstraint)>,
    madd_key: Option<(RegisterConstraintKey, &'env RegisterInstructionConstraint)>,
}

impl<'env> EmitRows<'env> {
    fn resolve(
        env: &'env ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        arch: Architecture,
    ) -> Option<Self> {
        let mat_row = env.constraint(keys.materialize_i64)?;
        let copy_row = env.constraint(keys.copy_i64)?;
        let add_row = env.constraint(keys.add_i64)?;
        let sub_row = env.constraint(keys.subtract_i64)?;
        let mul_row = env.constraint(keys.multiply_i64)?;
        let ext_row = env.constraint(keys.extend_integer_word)?;
        if !is_untied(mat_row, 1)
            || !is_untied(copy_row, 2)
            || !is_untied(add_row, 3)
            || !is_untied(sub_row, 3)
            || !is_untied(mul_row, 3)
            || !is_untied(ext_row, 2)
        {
            return None;
        }
        let add_imm_key = (arch == Architecture::X86_64)
            .then(|| {
                env.constraint(keys.add_i64_immediate)
                    .filter(|r| is_untied(r, 2))
                    .map(|r| (keys.add_i64_immediate, r))
            })
            .flatten();
        let sub_imm_key = env
            .constraint(keys.subtract_i64_immediate)
            .filter(|r| is_untied(r, 2))
            .map(|r| (keys.subtract_i64_immediate, r));
        let madd_key = (arch == Architecture::Aarch64)
            .then(|| {
                keys.multiply_add_i64.and_then(|k| {
                    env.constraint(k)
                        .filter(|r| is_untied(r, 4))
                        .map(|r| (k, r))
                })
            })
            .flatten();
        Some(Self {
            arch,
            mat_key: keys.materialize_i64,
            mat_row,
            copy_key: keys.copy_i64,
            copy_row,
            add_key: keys.add_i64,
            add_row,
            sub_key: keys.subtract_i64,
            sub_row,
            mul_key: keys.multiply_i64,
            mul_row,
            ext_key: keys.extend_integer_word,
            ext_row,
            add_imm_key,
            sub_imm_key,
            madd_key,
        })
    }

    fn rewrite_caps(&self, flags_live: bool) -> TargetRewriteCaps {
        let add_safe = !flags_live || self.add_row.clobbers.is_empty();
        let ext_safe = !flags_live || self.ext_row.clobbers.is_empty();
        let max_add_shifted_left = if !add_safe {
            0
        } else {
            match self.arch {
                Architecture::Aarch64 => 63,
                Architecture::X86_64 => 3,
                Architecture::Wasm32 | Architecture::Wasm64 => 0,
            }
        };
        TargetRewriteCaps {
            max_add_shifted_left,
            has_madd: self
                .madd_key
                .is_some_and(|(_, r)| !flags_live || r.clobbers.is_empty()),
            has_shifted_alu: self.arch == Architecture::Aarch64 && add_safe,
            has_add_imm: self
                .add_imm_key
                .is_some_and(|(_, r)| !flags_live || r.clobbers.is_empty()),
            has_sub_imm_u12: self
                .sub_imm_key
                .is_some_and(|(_, r)| !flags_live || r.clobbers.is_empty()),
            can_introduce_shift_or_mask: ext_safe,
        }
    }

    fn can_emit_node(&self, node: ENode, flags_live: bool) -> bool {
        let row = match node {
            ENode::External(_) => return true,
            ENode::Const(_) => self.mat_row,
            ENode::Add(_, _) => self.add_row,
            ENode::Sub(_, _) | ENode::And(_, _) | ENode::Or(_, _) | ENode::Xor(_, _) => {
                self.sub_row
            }
            ENode::Mul(_, _) => self.mul_row,
            ENode::AddImm(_, _) => match self.add_imm_key {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::SubImm(_, _) => match self.sub_imm_key {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::AddShiftedLeft { shift, .. } => {
                let max_s = match self.arch {
                    Architecture::Aarch64 => 63,
                    Architecture::X86_64 => 3,
                    Architecture::Wasm32 | Architecture::Wasm64 => 0,
                };
                if shift == 0 || shift > max_s {
                    return false;
                }
                self.add_row
            }
            ENode::ShiftedAlu { shift, .. } => {
                if self.arch != Architecture::Aarch64 || !(1..=63).contains(&shift) {
                    return false;
                }
                self.add_row
            }
            ENode::Madd { .. } => match self.madd_key {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::ShlImm(_, s) | ENode::ShrUImm(_, s) | ENode::ShrSImm(_, s) => {
                if !(1..=63).contains(&s) {
                    return false;
                }
                self.ext_row
            }
            ENode::AndMask(_, w) => {
                if !(1..=63).contains(&w) {
                    return false;
                }
                self.ext_row
            }
            ENode::Not(_) | ENode::Zext(_, _) | ENode::Sext(_, _) => self.ext_row,
        };
        !flags_live || row.clobbers.is_empty()
    }

    fn build_copy(
        &self,
        src: VirtualRegisterId,
        dst: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: self.copy_key,
            operands: make_operands(self.copy_row, &[src, dst]),
            implicit_uses: self.copy_row.implicit_uses.clone(),
            implicit_defs: self.copy_row.implicit_defs.clone(),
            clobbers: self.copy_row.clobbers.clone(),
            provenance,
        }
    }

    fn build_instruction(
        &self,
        node: ENode,
        dst: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
        resolve: impl Fn(EClassId) -> Option<VirtualRegisterId>,
    ) -> Option<SelectedInstruction> {
        let make = |kind: SelectedInstructionKind,
                    key: RegisterConstraintKey,
                    row: &RegisterInstructionConstraint,
                    regs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id,
                kind,
                constraint: key,
                operands: make_operands(row, regs),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance,
            }
        };

        Some(match node {
            ENode::External(_) => return None,
            ENode::Const(c) => make(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(c)),
                },
                self.mat_key,
                self.mat_row,
                &[dst],
            ),
            ENode::Add(a, b) => make(
                SelectedInstructionKind::WrappingAddI64,
                self.add_key,
                self.add_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Sub(a, b) => make(
                SelectedInstructionKind::WrappingSubtractI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Mul(a, b) => make(
                SelectedInstructionKind::WrappingMultiplyI64,
                self.mul_key,
                self.mul_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::AddImm(a, offset) => {
                let (key, row) = self.add_imm_key?;
                make(
                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::SubImm(a, imm) => {
                let (key, row) = self.sub_imm_key?;
                make(
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(imm)),
                    },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::AddShiftedLeft { base, index, shift } => make(
                SelectedInstructionKind::AddShiftedLeftI64 { shift },
                self.add_key,
                self.add_row,
                &[resolve(base)?, resolve(index)?, dst],
            ),
            ENode::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => make(
                SelectedInstructionKind::ShiftedAluI64 {
                    op,
                    shift_kind: dir,
                    shift,
                },
                self.add_key,
                self.add_row,
                &[resolve(lhs)?, resolve(rhs)?, dst],
            ),
            ENode::Madd { lhs, rhs, addend } => {
                let (key, row) = self.madd_key?;
                make(
                    SelectedInstructionKind::MultiplyAddI64,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, dst],
                )
            }
            ENode::ShlImm(a, shift) => make(
                SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::ShrUImm(a, shift) => make(
                SelectedInstructionKind::ShiftRightU64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::ShrSImm(a, shift) => make(
                SelectedInstructionKind::ShiftRightI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::And(a, b) => make(
                SelectedInstructionKind::BitwiseAndI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Or(a, b) => make(
                SelectedInstructionKind::BitwiseOrI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Xor(a, b) => make(
                SelectedInstructionKind::BitwiseXorI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Not(a) => make(
                SelectedInstructionKind::BitwiseNotI64,
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::AndMask(a, width) => make(
                SelectedInstructionKind::BitwiseAndI64Mask { width },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::Zext(a, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::ZeroExtendU8,
                    16 => SelectedInstructionKind::ZeroExtendU16,
                    32 => SelectedInstructionKind::ZeroExtendU32,
                    _ => return None,
                };
                make(kind, self.ext_key, self.ext_row, &[resolve(a)?, dst])
            }
            ENode::Sext(a, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::SignExtendI8,
                    16 => SelectedInstructionKind::SignExtendI16,
                    32 => SelectedInstructionKind::SignExtendI32,
                    _ => return None,
                };
                make(kind, self.ext_key, self.ext_row, &[resolve(a)?, dst])
            }
        })
    }
}

fn is_untied(row: &RegisterInstructionConstraint, arity: usize) -> bool {
    row.operands.len() == arity
        && row
            .operands
            .iter()
            .all(|op| op.tied_to.is_none() && op.fixed_view.is_none())
}

fn make_operands(
    row: &RegisterInstructionConstraint,
    regs: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    row.operands
        .iter()
        .zip(regs.iter().copied())
        .map(|(spec, vr)| SelectedOperand {
            operand: spec.operand,
            virtual_register: vr,
            access: spec.access,
            class: spec.class,
            fixed_view: spec.fixed_view,
            tied_to: spec.tied_to,
            early_clobber: spec.early_clobber,
        })
        .collect()
}

fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(v) => u64::try_from(v).ok(),
        IntegerValue::Signed(v) => i64::try_from(v).ok().map(|s| s as u64),
    }
}

fn alloc_inst_id(next_inst_id: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_inst_id);
    *next_inst_id = next_inst_id.saturating_add(1);
    id
}

fn alloc_scratch_vreg(
    next_vreg_id: &mut u32,
    gpr64_class: RegisterClassId,
    defining_inst: SelectedInstructionId,
    out: &mut Vec<VirtualRegister>,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id = next_vreg_id.saturating_add(1);
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    out.push(VirtualRegister {
        id,
        scalar_type: u64_type,
        class: gpr64_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: defining_inst,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    source: &SelectedInstructionProvenance,
) {
    let mut dst = target.clone().into_data();
    let src = source.clone().into_data();
    for op in src.operations {
        if !dst.operations.contains(&op) {
            dst.operations.push(op);
        }
    }
    for val in src.values {
        if !dst.values.contains(&val) {
            dst.values.push(val);
        }
    }
    for edge in src.edges {
        if !dst.edges.contains(&edge) {
            dst.edges.push(edge);
        }
    }
    for obl in src.obligations {
        if !dst.obligations.contains(&obl) {
            dst.obligations.push(obl);
        }
    }
    for work in src.work {
        if !dst.work.contains(&work) {
            dst.work.push(work);
        }
    }
    *target = SelectedInstructionProvenance::from_data(dst);
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn i64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
    }

    /// Helper: build a single-block leaf function with `n_params` 64-bit entry
    /// parameters (`v0..v{n-1}`), a body of instructions, and `ReturnScalar(ret_vreg)`.
    fn build_single_block_fn(
        target: NativeTarget,
        n_params: u32,
        extra_vregs: u32,
        insts: Vec<SelectedInstruction>,
        ret_vreg: VirtualRegisterId,
    ) -> (
        SelectedFunction,
        ValidatedTargetRegisterEnvironment,
        SelectedConstraintKeys,
        RegisterClassId,
    ) {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let ret_id = SelectedInstructionId(insts.len() as u32);

        let mut vregs = Vec::new();
        for i in 0..n_params {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(i),
                scalar_type: i64_type(),
                class: gpr64_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: i as usize,
                    source_value: ValueId::new(u64::from(100 + i)).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        for i in 0..extra_vregs {
            let vid = n_params + i;
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(vid),
                scalar_type: u64_type(),
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let ret_inst = SelectedInstruction {
            id: ret_id,
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: keys.return_i64,
            operands: make_operands(ret_row, &[ret_vreg]),
            implicit_uses: ret_row.implicit_uses.clone(),
            implicit_defs: ret_row.implicit_defs.clone(),
            clobbers: ret_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };

        let contracts = SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: Vec::new(),
                edges: vec![EdgeId::new(1).unwrap()],
            },
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vregs,
        };
        let func = SelectedFunction {
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
            contracts: Arc::new(contracts),
        };
        (func, env, keys, gpr64_class)
    }

    #[test]
    fn aegraph_dp_prefers_add_shifted_left_over_mul_by_3_5_9_on_both_isas() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (multiplier, expected_shift) in [(3u64, 1u8), (5, 2), (9, 3)] {
                let env = baseline_target_register_environment(target).unwrap();
                let keys = env.selected_keys();
                let mat_row = env.constraint(keys.materialize_i64).unwrap();
                let mul_row = env.constraint(keys.multiply_i64).unwrap();

                let insts = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(multiplier)),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mat_row, &[VirtualRegisterId(1)]),
                        implicit_uses: mat_row.implicit_uses.clone(),
                        implicit_defs: mat_row.implicit_defs.clone(),
                        clobbers: mat_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::WrappingMultiplyI64,
                        constraint: keys.multiply_i64,
                        operands: make_operands(
                            mul_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ),
                        implicit_uses: mul_row.implicit_uses.clone(),
                        implicit_defs: mul_row.implicit_defs.clone(),
                        clobbers: mul_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                let (mut func, env, keys, gpr64) =
                    build_single_block_fn(target, 1, 2, insts, VirtualRegisterId(2));

                let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
                assert!(changed, "expected x * {multiplier} to optimize on {target:?}");
                assert_eq!(func.blocks[0].instructions.len(), 1);
                assert_eq!(
                    func.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::AddShiftedLeftI64 {
                        shift: expected_shift
                    }
                );
                selected_instructions::verify_selected_function_invariants(&func).unwrap();
            }
        }
    }

    #[test]
    fn aegraph_dp_fuses_multiply_add_into_madd_on_aarch64_and_keeps_valid_on_x86_64() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let mul_row = env.constraint(keys.multiply_i64).unwrap();
            let add_row = env.constraint(keys.add_i64).unwrap();

            // v3 = v0 * v1; v4 = v2 + v3; return v4
            let insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::WrappingMultiplyI64,
                    constraint: keys.multiply_i64,
                    operands: make_operands(
                        mul_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(3),
                        ],
                    ),
                    implicit_uses: mul_row.implicit_uses.clone(),
                    implicit_defs: mul_row.implicit_defs.clone(),
                    clobbers: mul_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::WrappingAddI64,
                    constraint: keys.add_i64,
                    operands: make_operands(
                        add_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                            VirtualRegisterId(4),
                        ],
                    ),
                    implicit_uses: add_row.implicit_uses.clone(),
                    implicit_defs: add_row.implicit_defs.clone(),
                    clobbers: add_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 3, 2, insts, VirtualRegisterId(4));

            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            if target.architecture == Architecture::Aarch64 {
                assert!(changed, "expected a + b * c to fuse into MultiplyAddI64 on AArch64");
                assert_eq!(func.blocks[0].instructions.len(), 1);
                assert_eq!(
                    func.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::MultiplyAddI64
                );
            } else {
                // x86-64 has no MultiplyAddI64 encoding; must NOT emit invalid madd.
                assert!(!func
                    .blocks[0]
                    .instructions
                    .iter()
                    .any(|i| i.kind == SelectedInstructionKind::MultiplyAddI64));
            }
            selected_instructions::verify_selected_function_invariants(&func).unwrap();
        }
    }

    #[test]
    fn aegraph_eliminates_redundant_algebra_and_uses_proved_value_ranges() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = v0 ^ v0 (= 0)
        // v2 = ZeroExtendU8(v0) (elided via ProvedValueRanges: 0 <= v0 <= 255!)
        // v3 = v2 + v1 (= v0 + 0 = v0!)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::BitwiseXorI64,
                constraint: keys.subtract_i64,
                operands: make_operands(
                    sub_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                    ],
                ),
                implicit_uses: sub_row.implicit_uses.clone(),
                implicit_defs: sub_row.implicit_defs.clone(),
                clobbers: sub_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ZeroExtendU8,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));

        // Prove `0 <= v0 <= 200` (fits in u8!).
        let ranges = MachineValueRanges {
            parameters: vec![(
                ValueId::new(100).unwrap(),
                ValueRange::new(0, 200).unwrap(),
            )],
            return_range: None,
        };

        let changed =
            optimize_function_aegraph(&mut func, &env, &keys, gpr64, Some(&ranges));
        assert!(changed);
        // Entire 3-instruction chain collapses to a single CopyI64(v0 -> v3)!
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CopyI64
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[1].virtual_register,
            VirtualRegisterId(3)
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn sethi_ullman_dp_reorders_asymmetric_tree_to_reduce_peak_register_pressure() {
        // Build an asymmetric expression tree:
        //   left  = v0 + v1 (regs_needed = 2)
        //   right = ((v2 + v3) + (v4 + v5)) (regs_needed = 3)
        //   root  = left + right
        // Evaluating `left` first holds `left` live while computing `right` (peak = 4).
        // Sethi-Ullman schedules `right` (regs=3) BEFORE `left` (regs=2) -> peak = 3!
        let mut eg = AeGraph::with_capacity(16);
        let v0 = eg.add(ENode::External(VirtualRegisterId(0)));
        let v1 = eg.add(ENode::External(VirtualRegisterId(1)));
        let v2 = eg.add(ENode::External(VirtualRegisterId(2)));
        let v3 = eg.add(ENode::External(VirtualRegisterId(3)));
        let v4 = eg.add(ENode::External(VirtualRegisterId(4)));
        let v5 = eg.add(ENode::External(VirtualRegisterId(5)));

        let left = eg.add(ENode::Add(v0, v1));
        let r_a = eg.add(ENode::Add(v2, v3));
        let r_b = eg.add(ENode::Add(v4, v5));
        let right = eg.add(ENode::Add(r_a, r_b));
        let root = eg.add(ENode::Add(left, right));

        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        let dp = DpExtraction::solve(&eg, &model);

        assert_eq!(dp.class_cost(&eg, left).unwrap().regs_needed, 2);
        assert_eq!(dp.class_cost(&eg, right).unwrap().regs_needed, 3);
        assert_eq!(dp.class_cost(&eg, root).unwrap().regs_needed, 3);

        let schedule = dp.schedule_roots(&eg, &[root]);
        let pos_left = schedule.iter().position(|&c| c == left).unwrap();
        let pos_right = schedule.iter().position(|&c| c == right).unwrap();
        assert!(
            pos_right < pos_left,
            "Sethi-Ullman must schedule heavier child `right` (regs=3) before `left` (regs=2)"
        );

        let peak = dp_extract::measure_peak_live_regs(&eg, &dp, &schedule, &[root]);
        assert!(
            peak <= 3,
            "expected Sethi-Ullman schedule peak live regs <= 3, got {peak}"
        );
    }

    #[test]
    fn sethi_ullman_spill_penalty_steers_choice_under_tight_register_budget() {
        // Suppose class C has two equivalent representations:
        //   Form A: Add(v0, v1) where v0, v1 are deep trees (regs_needed = 4, cycles = 4)
        //   Form B: ShlImm(v0, 1) (regs_needed = 3, cycles = 5 via chain of shifts)
        // Under a generous register budget (24), DP picks Form A (4 cycles < 5 cycles).
        // Under a tight register budget (3) with spill_penalty = 5, Form A costs
        // 4 + (4 - 3) * 5 = 9 cycles, so DP picks Form B (5 cycles, 0 spills)!
        let mut eg = AeGraph::with_capacity(16);
        let a = eg.add(ENode::External(VirtualRegisterId(0)));
        let b = eg.add(ENode::External(VirtualRegisterId(1)));
        let c = eg.add(ENode::External(VirtualRegisterId(2)));
        let d = eg.add(ENode::External(VirtualRegisterId(3)));
        // Two 2-reg subtrees -> binary combine needs 3 regs.
        let t1 = eg.add(ENode::Add(a, b));
        let t2 = eg.add(ENode::Add(c, d));
        let high_reg_root = eg.add(ENode::Add(t1, t2)); // cycles = 3, regs = 3

        // Add a slower but lower-register equivalent (regs = 2, cycles = 4):
        let s1 = eg.add(ENode::ShlImm(t1, 1));
        let s2 = eg.add(ENode::ShlImm(s1, 1));
        let s3 = eg.add(ENode::ShlImm(s2, 1)); // cycles = 4, regs = 2
        eg.union_acyclic(high_reg_root, s3);
        eg.rebuild();

        let wide_budget = TargetCostModel {
            arch: Architecture::Aarch64,
            target_reg_budget: 24,
            spill_penalty_per_reg: 5,
        };
        let dp_wide = DpExtraction::solve(&eg, &wide_budget);
        let chosen_wide = dp_wide.class_cost(&eg, high_reg_root).unwrap();
        assert_eq!(chosen_wide.cycle_cost, 3);
        assert_eq!(chosen_wide.regs_needed, 3);

        let tight_budget = TargetCostModel {
            arch: Architecture::Aarch64,
            target_reg_budget: 2,
            spill_penalty_per_reg: 5,
        };
        let dp_tight = DpExtraction::solve(&eg, &tight_budget);
        let chosen_tight = dp_tight.class_cost(&eg, high_reg_root).unwrap();
        assert_eq!(chosen_tight.regs_needed, 2);
        assert_eq!(chosen_tight.total_cost, 4);
    }

    #[test]
    fn aegraph_respects_memory_and_flag_barriers_without_reordering() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

        // Compare sets flags -> Mul(v0, 4) runs WHILE FLAGS ARE LIVE -> MaterializeBoolean reads flags.
        // On x86-64, ShiftLeftI64Immediate clobbers RFLAGS, so aegraph MUST NOT
        // introduce ShiftLeftI64Immediate while flags are live!
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CompareI64,
                constraint: keys.compare_i64,
                operands: make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: cmp_row.implicit_uses.clone(),
                implicit_defs: cmp_row.implicit_defs.clone(),
                clobbers: cmp_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(4),
                },
                constraint: keys.materialize_i64,
                operands: make_operands(mat_row, &[VirtualRegisterId(2)]),
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingMultiplyI64,
                constraint: keys.multiply_i64,
                operands: make_operands(
                    mul_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: mul_row.implicit_uses.clone(),
                implicit_defs: mul_row.implicit_defs.clone(),
                clobbers: mul_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: make_operands(mat_bool_row, &[VirtualRegisterId(4)]),
                implicit_uses: mat_bool_row.implicit_uses.clone(),
                implicit_defs: mat_bool_row.implicit_defs.clone(),
                clobbers: mat_bool_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 2, 3, insts, VirtualRegisterId(4));
        let _ = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);

        // CompareI64 must remain before MaterializeBooleanEqual, and no
        // ShiftLeftI64Immediate may have been introduced across live flags.
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        let cmp_pos = kinds
            .iter()
            .position(|k| *k == SelectedInstructionKind::CompareI64)
            .unwrap();
        let bool_pos = kinds
            .iter()
            .position(|k| *k == SelectedInstructionKind::MaterializeBooleanEqual)
            .unwrap();
        assert!(cmp_pos < bool_pos);
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::ShiftLeftI64Immediate { .. })),
            "must not emit flag-clobbering ShiftLeftI64Immediate while RFLAGS are live"
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_fuses_chained_shifts_and_eliminates_double_negation() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = ~v0; v2 = ~v1 (= v0); v3 = v2 << 2; v4 = v3 << 3 (= v0 << 5)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::BitwiseNotI64,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::BitwiseNotI64,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(2)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(2), VirtualRegisterId(3)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(3), VirtualRegisterId(4)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 4, insts, VirtualRegisterId(4));
        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed);
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 5 }
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_never_reorders_or_fuses_across_load_barrier() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let load_key = keys.load64.unwrap();
        let load_row = env.constraint(load_key).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = v0 << 2; v2 = Load64(v0); v3 = v2 + v1
        // Load64 is a memory barrier splitting v1 and v3 into separate regions;
        // Load64 must stay in order and never be moved or fused.
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load_key,
                operands: make_operands(load_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                implicit_uses: load_row.implicit_uses.clone(),
                implicit_defs: load_row.implicit_defs.clone(),
                clobbers: load_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));
        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(!changed, "pure regions split by Load64 barrier must remain untouched");
        assert_eq!(
            func.blocks[0].instructions[1].kind,
            SelectedInstructionKind::Load64 { byte_offset: 0 }
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }
}
