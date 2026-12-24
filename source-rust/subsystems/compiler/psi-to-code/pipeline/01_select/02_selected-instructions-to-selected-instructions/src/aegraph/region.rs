// Builds, saturates, extracts, places, and emits a single maximal pure
// expression region for `aegraph`, committing only when the proposal improves cost.

use super::MAX_SATURATION_ITERS;
#[cfg(feature = "dag-bytes")]
use super::byte_capture;
use super::byte_cost;
use super::copy_validation;
#[cfg(feature = "dag-profile")]
use super::dag_profile;
use super::dp_extract::{self, DpExtraction, TargetCostModel};
use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use super::emit_rows::{
    EmitRows, alloc_inst_id, alloc_scratch_vreg, checked_arithmetic_kind, integer_value_to_u64,
    merge_provenance_into,
};
use super::placement;
use super::rewrites::{self, KnownFlagOutcome};
#[cfg(feature = "dag-profile")]
use super::schedule_oracle;
#[cfg(feature = "dag-trial")]
use super::trial;
use register_model::{RegisterClassId, RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegister,
    VirtualRegisterId,
};
use target::Architecture;

/// Runs `AeGraph` construction, saturation, Sethi-Ullman DP extraction, and
/// emission for a single maximal pure region. Returns `Some(new_insts)` iff
/// the region was improved.
const NO_REGION_POS: u32 = u32::MAX;

/// Hoisted per-function scratch buffers reused across all pure regions, resetting
/// only the `touched_vregs` indices in O(|region|) instead of O(vreg_cap) per region.
pub(super) struct RegionScratch {
    #[cfg(feature = "dag-trial")]
    pub(super) decision: Option<trial::Decision>, // Optional trial-mode acceptance filter.
    internal_uses: Vec<u32>,      // Region-internal read count per vreg ID.
    defined_in_region: Vec<bool>, // True for vregs defined inside the current pure region.
    vreg_to_class: Vec<u32>,      // Canonical `EClassId.0` per vreg ID, or `NO_REGION_POS`.
    orig_last_ext_use: Vec<u32>,  // Last region index reading each external vreg in the input.
    new_last_ext_use: Vec<u32>,   // Last schedule index reading each external vreg in the proposal.
    peak_rem_uses: Vec<u32>,      // Scratch remaining-use / SIMD tail buffer reused across regions.
    peak_live: Vec<bool>,         // Scratch liveness flags for `region_peak_live_regs`.
    simd_costs: Vec<dp_extract::OpCost>, // Original followed by proposed arithmetic `OpCost`s for `placed_score`.
    touched_vregs: Vec<u32>, // Vregs dirtied in this region so `reset_touched` stays O(|region|).
    pub(super) live_out_vregs: Vec<(VirtualRegisterId, usize)>, // `(dst_vreg, orig_pos)` pairs live past the region.
    used_ext_vregs: Vec<VirtualRegisterId>, // External vregs read by the original region.
    pub(super) root_classes: Vec<EClassId>, // Canonical e-classes corresponding 1:1 with `live_out_vregs`.
    pub(super) region_live_units: Vec<RegisterUnitId>, // Implicit physical units live across this region (e.g. flags).
    egraph: AeGraph, // Recycled per-region e-graph arena (zero allocs after warmup).
    saturate_scratch: rewrites::SaturateScratch,
    dp_scratch: dp_extract::DpScratch,
    dp_schedule: Vec<EClassId>,
    dp_emitted: Vec<bool>,
    class_sched_pos: Vec<u32>,
    primary_root_for_class: Vec<Option<(VirtualRegisterId, usize)>>,
    preserved_orig_pos: Vec<bool>,
    class_vreg_buf: Vec<Option<VirtualRegisterId>>,
    checked_operand_for_class: Vec<Option<(VirtualRegisterId, usize)>>,
}

impl RegionScratch {
    pub(super) fn new(vreg_cap: usize) -> Self {
        Self {
            #[cfg(feature = "dag-trial")]
            decision: None,
            internal_uses: vec![0u32; vreg_cap],
            defined_in_region: vec![false; vreg_cap],
            vreg_to_class: vec![NO_REGION_POS; vreg_cap],
            orig_last_ext_use: vec![NO_REGION_POS; vreg_cap],
            new_last_ext_use: vec![NO_REGION_POS; vreg_cap],
            peak_rem_uses: vec![0u32; vreg_cap],
            peak_live: vec![false; vreg_cap],
            simd_costs: Vec::new(),
            touched_vregs: Vec::new(),
            live_out_vregs: Vec::new(),
            used_ext_vregs: Vec::new(),
            root_classes: Vec::new(),
            region_live_units: Vec::new(),
            egraph: AeGraph::empty(),
            saturate_scratch: rewrites::SaturateScratch::default(),
            dp_scratch: dp_extract::DpScratch::default(),
            dp_schedule: Vec::new(),
            dp_emitted: Vec::new(),
            class_sched_pos: Vec::new(),
            primary_root_for_class: Vec::new(),
            preserved_orig_pos: Vec::new(),
            class_vreg_buf: Vec::new(),
            checked_operand_for_class: Vec::new(),
        }
    }

    pub(super) fn prepare(&mut self, vreg_cap: usize) {
        if self.internal_uses.len() < vreg_cap {
            self.internal_uses.resize(vreg_cap, 0u32);
            self.defined_in_region.resize(vreg_cap, false);
            self.vreg_to_class.resize(vreg_cap, NO_REGION_POS);
            self.orig_last_ext_use.resize(vreg_cap, NO_REGION_POS);
            self.new_last_ext_use.resize(vreg_cap, NO_REGION_POS);
            self.peak_live.resize(vreg_cap, false);
        }
        if self.peak_rem_uses.len() < vreg_cap {
            self.peak_rem_uses.resize(vreg_cap, 0u32);
        }
        self.region_live_units.clear();
    }

    #[inline]
    fn vreg_class_at(&self, index: usize) -> Option<EClassId> {
        self.vreg_to_class
            .get(index)
            .copied()
            .filter(|&id| id != NO_REGION_POS)
            .map(EClassId)
    }

    #[inline]
    pub(super) fn orig_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.orig_last_ext_use
            .get(index)
            .copied()
            .filter(|&pos| pos != NO_REGION_POS)
            .map(|pos| pos as usize)
    }

    #[inline]
    fn new_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.new_last_ext_use
            .get(index)
            .copied()
            .filter(|&pos| pos != NO_REGION_POS)
            .map(|pos| pos as usize)
    }

    fn reset_touched(&mut self) {
        for raw in self.touched_vregs.drain(..) {
            let idx = raw as usize;
            self.internal_uses[idx] = 0;
            self.defined_in_region[idx] = false;
            self.vreg_to_class[idx] = NO_REGION_POS;
            self.orig_last_ext_use[idx] = NO_REGION_POS;
            self.new_last_ext_use[idx] = NO_REGION_POS;
            self.peak_rem_uses[idx] = 0;
            self.peak_live[idx] = false;
        }
        self.live_out_vregs.clear();
        self.used_ext_vregs.clear();
        self.root_classes.clear();
        self.simd_costs.clear();
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn optimize_pure_region(
    region: &[SelectedInstruction],
    known_flags: Option<KnownFlagOutcome>,
    vreg_cap: usize,
    total_uses: &[u32],
    known_consts: &[Option<u64>],
    entry_ranges: &[Option<operation_evidence::value_ranges::ValueRange>],
    is_vec128: &[bool],
    emit_rows: &EmitRows<'_>,
    model: &TargetCostModel,
    gpr64_class: RegisterClassId,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    new_scratch_vregs: &mut Vec<VirtualRegister>,
    scratch: &mut RegionScratch,
    #[cfg(feature = "dag-profile")] profile: Option<&mut dag_profile::Block>,
    #[cfg(feature = "dag-bytes")] capture: Option<&mut byte_capture::Capture>,
) -> Option<(Vec<SelectedInstruction>, i64)> {
    optimize_pure_region_with_lanes(
        region,
        known_flags,
        vreg_cap,
        total_uses,
        known_consts,
        entry_ranges,
        None,
        is_vec128,
        emit_rows,
        model,
        gpr64_class,
        next_inst_id,
        next_vreg_id,
        new_scratch_vregs,
        scratch,
        #[cfg(feature = "dag-profile")]
        profile,
        #[cfg(feature = "dag-bytes")]
        capture,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn optimize_pure_region_with_lanes(
    region: &[SelectedInstruction],
    known_flags: Option<KnownFlagOutcome>,
    vreg_cap: usize,
    total_uses: &[u32],
    known_consts: &[Option<u64>],
    entry_ranges: &[Option<operation_evidence::value_ranges::ValueRange>],
    entry_range_lanes: Option<&[super::egraph::VectorLaneWidth]>,
    is_vec128: &[bool],
    emit_rows: &EmitRows<'_>,
    model: &TargetCostModel,
    gpr64_class: RegisterClassId,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    new_scratch_vregs: &mut Vec<VirtualRegister>,
    scratch: &mut RegionScratch,
    #[cfg(feature = "dag-profile")] profile: Option<&mut dag_profile::Block>,
    #[cfg(feature = "dag-bytes")] mut capture: Option<&mut byte_capture::Capture>,
) -> Option<(Vec<SelectedInstruction>, i64)> {
    if region.len() >= NO_REGION_POS as usize {
        return None;
    }
    scratch.reset_touched();

    // Count uses internal to this region so we know which defs are live-out.
    for inst in region {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        let dst_idx = dst.0 as usize;
        if dst_idx < vreg_cap {
            scratch.touched_vregs.push(dst.0);
            scratch.defined_in_region[dst_idx] = true;
        }
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap {
                scratch.touched_vregs.push(op.virtual_register.0);
                scratch.internal_uses[idx] = scratch.internal_uses[idx].saturating_add(1);
            }
        }
    }

    // Identify live-out roots (defined in region, used outside region).
    for (pos, inst) in region.iter().enumerate() {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        let idx = dst.0 as usize;
        if total_uses[idx] > scratch.internal_uses[idx] {
            scratch.live_out_vregs.push((dst, pos));
        }
    }
    if scratch.live_out_vregs.is_empty() {
        // Only a pure region with no live clobbers, provenance obligations/work,
        // or demanded results can be replaced by the empty sequence. Edge and
        // memory operations have already been excluded by the region boundary.
        if region.iter().all(|row| {
            row.provenance.work.is_empty()
                && row.provenance.obligations.is_empty()
                && row.provenance.operations.is_empty()
                && row.provenance.edges.is_empty()
                && row.provenance.inlined_obligations().is_empty()
                && row
                    .clobbers
                    .iter()
                    .all(|unit| !scratch.region_live_units.contains(unit))
        }) {
            #[cfg(feature = "dag-bytes")]
            if let Some(capture) = capture {
                capture.empty();
            }
            #[cfg(feature = "dag-trial")]
            if scratch
                .decision
                .as_ref()
                .is_some_and(|control| !control.inspect(model.arch, region, &[], true))
            {
                return None;
            }
            copy_validation::check(region, &[], total_uses, known_consts, emit_rows)?;
            return Some((Vec::new(), 0));
        }
        return None;
    }

    // Recycle AeGraph across pure regions so steady-state regions make zero heap allocs.
    let est_nodes = region.len().saturating_mul(2).max(16);
    let mut eg = std::mem::replace(&mut scratch.egraph, AeGraph::empty());
    eg.reset_for(est_nodes);
    let mut saturate_scratch_slot = std::mem::take(&mut scratch.saturate_scratch);
    let mut dp_scratch_slot = std::mem::take(&mut scratch.dp_scratch);
    let mut dp_schedule_slot = std::mem::take(&mut scratch.dp_schedule);
    let mut dp_emitted_slot = std::mem::take(&mut scratch.dp_emitted);
    let mut class_sched_pos_slot = std::mem::take(&mut scratch.class_sched_pos);
    let mut primary_root_slot = std::mem::take(&mut scratch.primary_root_for_class);
    let result = (|| -> Option<(Vec<SelectedInstruction>, i64)> {
        let vreg_to_class = &mut scratch.vreg_to_class;

        let get_or_external =
            |eg: &mut AeGraph, vreg_to_class: &mut [u32], v: VirtualRegisterId| -> EClassId {
                let idx = v.0 as usize;
                if vreg_to_class[idx] != NO_REGION_POS {
                    return eg.find(EClassId(vreg_to_class[idx]));
                }
                let leaf = if is_vec128[idx] {
                    ENode::ExternalVec(v)
                } else {
                    ENode::External(v)
                };
                let c = eg.add(leaf);
                if !is_vec128[idx]
                    && let Some(val) = known_consts[idx]
                {
                    eg.add_equivalent(c, ENode::Const(val));
                }
                if let Some(range) = entry_ranges[idx] {
                    let lane = entry_range_lanes
                        .and_then(|lanes| lanes.get(idx).copied())
                        .unwrap_or(super::egraph::VectorLaneWidth::Any);
                    eg.refine_value_range_with_lane(c, range, lane);
                }
                let canon = eg.find(c);
                vreg_to_class[idx] = canon.0;
                canon
            };

        // Baseline cost of the unoptimized region (sum of latencies of instructions
        // currently in the region).
        let mut baseline_cycles: u32 = 0;
        let mut checked_arithmetic = Vec::new();
        // Price regions made entirely of untied Vec128 rows. Destructive
        // SSE operands and wider registers remain graph boundaries.
        let vector_region = model.prices_simd()
            && region.iter().all(|instruction| {
                instruction
                    .operands
                    .last()
                    .is_some_and(|destination| is_vec128[destination.virtual_register.0 as usize])
            });

        for (orig_pos, inst) in region.iter().enumerate() {
            let dst = inst.operands[inst.operands.len() - 1].virtual_register;
            #[allow(clippy::wildcard_enum_match_arm)]
        // Only instructions admitted by `is_pure_aegraph_inst` enter this loop.
        let class = match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => {
                let c = integer_value_to_u64(value)?;
                baseline_cycles =
                    baseline_cycles.saturating_add(model.node_latency(ENode::Const(c)));
                eg.add(ENode::Const(c))
            }
            SelectedInstructionKind::CopyI64 => {
                baseline_cycles = baseline_cycles.saturating_add(1);
                get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. } => {
                use SelectedInstructionKind as Kind;
                let left =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let right =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let node = match inst.kind {
                    Kind::WrappingAddI64 | Kind::ExactAddI64 { .. } => ENode::Add(left, right),
                    Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. } => {
                        ENode::Sub(left, right)
                    }
                    Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. } => {
                        ENode::Mul(left, right)
                    }
                    _ => return None,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                let result = eg.add(node);
                if let Kind::ExactAddI64 {
                    obligation,
                    accepted_fact,
                }
                | Kind::ExactSubtractI64 {
                    obligation,
                    accepted_fact,
                }
                | Kind::ExactMultiplyI64 {
                    obligation,
                    accepted_fact,
                } = inst.kind
                {
                    checked_arithmetic.push((result, orig_pos, node, obligation, accepted_fact));
                }
                result
            }
            SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. } => {
                let source =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let (node, register_form) = match inst.kind {
                    SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
                        let literal = eg.add(ENode::Const(offset as i64 as u64));
                        (ENode::AddImm(source, offset), ENode::Add(source, literal))
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = eg.add(ENode::Const(value));
                        (
                            ENode::AddImm(source, i32::try_from(value).ok()?),
                            ENode::Add(source, literal),
                        )
                    }
                    SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = eg.add(ENode::Const(value));
                        (
                            ENode::SubImm(source, u32::try_from(value).ok()?),
                            ENode::Sub(source, literal),
                        )
                    }
                    _ => return None,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                // An earlier scalar fold must not hide the register alternative.
                let class = eg.add(node);
                eg.add_equivalent(class, register_form);
                if let SelectedInstructionKind::ExactAddI64Immediate {
                    obligation,
                    accepted_fact,
                    ..
                }
                | SelectedInstructionKind::ExactSubtractI64Immediate {
                    obligation,
                    accepted_fact,
                    ..
                } = inst.kind
                {
                    checked_arithmetic.push((
                        class,
                        orig_pos,
                        register_form,
                        obligation,
                        accepted_fact,
                    ));
                }
                eg.find(class)
            }
            SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
                let base =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let index =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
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
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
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
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::Madd { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShlImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrUImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                let input =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let field = ENode::ExtractBits(input, shift, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(field));
                eg.add(field)
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrSImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::And(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseOrI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Or(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseXorI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Xor(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseNotI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Not(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::AndMask(a, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU8 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU16 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU32 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI8 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI16 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI32 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SelectI64 { condition } => {
                let t = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let f = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Select {
                    transform: None,
                    cond: condition,
                    true_val: t,
                    false_val: f,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMaterializeZero => {
                let n = ENode::VecZero;
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                baseline_cycles = baseline_cycles.saturating_add(model.table.simd.copy.latency);
                get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulAddI16x8 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulSubI16x8Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let minuend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulSubI16x8 { lhs, rhs, minuend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraI16x8(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecNarrowI16x8ToU8x8Sat(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraNarrowI16x8ToU8x8Sat(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubI32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulI32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulAddI32x4 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let acc =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecFmaF32x4 { lhs, rhs, acc };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let acc =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecFmaF64x2 { lhs, rhs, acc };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecXorU64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecXorU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAndU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecOrU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAndI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenU8x8ToI16x8(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenLowI16x8ToI32x4(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenHighI16x8ToI32x4(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                let lo = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let hi = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecPackI32x4PairToI16x8Sat(lo, hi);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraI32x4(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSatAddI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSatSubI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            _ => return None,
        };
            // A single-definition word can first acquire a bound inside this
            // region. Refine its result class even when a bit-for-bit copy reuses
            // an existing class. Extensions have their own class, so their bounds
            // never transfer back to an unnormalized input. Packed facts bound lanes.
            let dst_idx = dst.0 as usize;
            if vector_region && inst.kind != SelectedInstructionKind::PackedCopy128Reg {
                // Before saturation each vector producer has exactly one form.
                // Reuse its target price instead of decoding the selected row again.
                let [original] = eg.class_nodes(class) else {
                    return None;
                };
                scratch.simd_costs.push(model.node_cost(eg.node(*original)));
            }
            if !is_vec128[dst_idx]
                && let Some(range) = entry_ranges[dst_idx]
            {
                eg.refine_value_range(class, range);
            }
            vreg_to_class[dst_idx] = class.0;
        }

        let caps = emit_rows.rewrite_caps(&scratch.region_live_units, known_flags);
        let pre_sat_nodes = eg.node_count();
        let sat_changed = rewrites::saturate_with_scratch(
            &mut eg,
            caps,
            MAX_SATURATION_ITERS,
            &mut saturate_scratch_slot,
        );
        #[cfg(all(
            not(feature = "dag-bytes"),
            not(feature = "dag-profile"),
            not(feature = "dag-trial")
        ))]
        if region.len() == 1
            && !sat_changed
            && eg.node_count() == pre_sat_nodes
            && eg.all_canonical()
            && scratch.live_out_vregs.len() == 1
        {
            let root_raw = scratch.vreg_to_class[scratch.live_out_vregs[0].0.0 as usize];
            if root_raw != NO_REGION_POS {
                let root_class = EClassId(root_raw);
                if eg.class_nodes(root_class).len() == 1 && eg.const_val(root_class).is_none() {
                    return None;
                }
            }
        }
        let _ = (pre_sat_nodes, sat_changed);
        #[cfg(feature = "dag-bytes")]
        if let Some(capture) = capture.as_deref_mut() {
            capture
                .exact_positions
                .extend(checked_arithmetic.iter().map(|entry| entry.1));
        }
        for (result, ..) in &mut checked_arithmetic {
            *result = eg.find_const(*result);
        }
        checked_arithmetic.sort_unstable_by_key(|&(result, orig_pos, ..)| (result.0, orig_pos));

        scratch
            .root_classes
            .extend(scratch.live_out_vregs.iter().map(|&(v, _)| {
                let raw = scratch.vreg_to_class[v.0 as usize];
                debug_assert_ne!(raw, NO_REGION_POS, "root defined");
                eg.find_const(EClassId(raw))
            }));
        let mut prices = std::cell::RefCell::new(byte_cost::RegionPrices::default());
        let dp = DpExtraction::solve_legal_roots_with_exact_preference_and_scratch(
            &eg,
            model,
            &scratch.root_classes,
            |node| emit_rows.can_emit_node(node, &scratch.region_live_units),
            |node| prices.borrow_mut().node_bytes(&eg, emit_rows, node),
            |class, node| {
                if checked_arithmetic.is_empty() {
                    return true;
                }
                let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
                let mut has_exact_entry = false;
                for &(result, _, checked, obligation, accepted_fact) in &checked_arithmetic[start..]
                {
                    if result != class {
                        break;
                    }
                    has_exact_entry = true;
                    if checked_arithmetic_kind(&eg, checked, node, obligation, accepted_fact)
                        .is_some()
                    {
                        return true;
                    }
                }
                !has_exact_entry
            },
            &mut dp_scratch_slot,
        )?;
        let schedule = dp.schedule_roots_into(
            &eg,
            &scratch.root_classes,
            &mut dp_schedule_slot,
            &mut dp_emitted_slot,
        );
        #[cfg(feature = "dag-profile")]
        if let Some(profile) = profile {
            if profile.record(&eg, model, &scratch.root_classes, &dp, schedule) {
                return None;
            }
            if model.arch == Architecture::Aarch64 && schedule_oracle::enabled() {
                if checked_arithmetic.is_empty() {
                    schedule_oracle::report(
                        &eg,
                        model,
                        &scratch.root_classes,
                        &dp,
                        &schedule,
                        emit_rows,
                        &scratch.region_live_units,
                    );
                } else {
                    eprintln!("DAG schedule skipped checked_arithmetic");
                }
            }
        }

        // Track original last use of external virtual registers so we never define a
        // live-out root early in the schedule while an external register that
        // originally died at or before that root's definition is still live.
        if schedule.len() >= NO_REGION_POS as usize {
            return None;
        }
        for (orig_pos, inst) in region.iter().enumerate() {
            for op in &inst.operands {
                if op.access == RegisterOperandAccess::Def {
                    continue;
                }
                let idx = op.virtual_register.0 as usize;
                if idx < vreg_cap && !scratch.defined_in_region[idx] {
                    if scratch.orig_last_ext_use[idx] == NO_REGION_POS {
                        scratch.used_ext_vregs.push(op.virtual_register);
                    }
                    scratch.orig_last_ext_use[idx] = orig_pos as u32;
                }
            }
        }
        #[cfg(feature = "dag-bytes")]
        if let Some(capture) = capture.as_deref_mut() {
            capture.record(&eg, model, &dp, schedule, emit_rows, scratch);
        }
        let class_count = eg.class_count();
        let class_sched_pos = &mut class_sched_pos_slot;
        class_sched_pos.clear();
        class_sched_pos.resize(class_count, NO_REGION_POS);
        for (sched_idx, &c) in schedule.iter().enumerate() {
            let root = eg.find_const(c);
            class_sched_pos[root.0 as usize] = sched_idx as u32;
            let cost = dp.class_cost(&eg, root)?;
            let node = eg.node(cost.best_node);
            let (children, child_count) = node.children();
            for &child in &children[..child_count] {
                let child_root = eg.find_const(child);
                if let Some(child_cost) = dp.class_cost(&eg, child_root)
                    && let ENode::External(v) | ENode::ExternalVec(v) =
                        eg.node(child_cost.best_node)
                    && (v.0 as usize) < vreg_cap
                {
                    scratch.new_last_ext_use[v.0 as usize] = sched_idx as u32;
                }
            }
        }
        for &(dst_vreg, _) in &scratch.live_out_vregs {
            let rc = eg.find_const(scratch.vreg_class_at(dst_vreg.0 as usize)?);
            let cost = dp.class_cost(&eg, rc)?;
            if let ENode::External(v) | ENode::ExternalVec(v) = eg.node(cost.best_node)
                && (v.0 as usize) < vreg_cap
            {
                scratch.new_last_ext_use[v.0 as usize] = schedule.len() as u32;
            }
        }

        // Account for any CopyI64 / PackedCopy128Reg needed when a live-out root
        // simplifies to an External vreg or shares an e-class with an earlier live-out root.
        let primary_root_for_class = &mut primary_root_slot;
        primary_root_for_class.clear();
        primary_root_for_class.resize(class_count, None);
        let mut external_copies = Vec::new();
        let mut internal_outputs = Vec::new();
        for &(dst_vreg, orig_pos) in &scratch.live_out_vregs {
            let rc = eg.find_const(scratch.vreg_class_at(dst_vreg.0 as usize)?);
            let cost = dp.class_cost(&eg, rc)?;
            if let ENode::External(source) | ENode::ExternalVec(source) = eg.node(cost.best_node) {
                if is_vec128[dst_vreg.0 as usize] && emit_rows.vec.copy_128.is_none() {
                    return None;
                }
                if source != dst_vreg {
                    external_copies.push((source, dst_vreg, orig_pos));
                }
            } else if primary_root_for_class[rc.0 as usize].is_none()
                && class_sched_pos[rc.0 as usize] != NO_REGION_POS
                && {
                    let sched_idx = class_sched_pos[rc.0 as usize] as usize;
                    !scratch.used_ext_vregs.iter().any(|&v| {
                        let vi = v.0 as usize;
                        scratch
                            .orig_last_ext_use_at(vi)
                            .is_some_and(|u| u <= orig_pos)
                            && scratch
                                .new_last_ext_use_at(vi)
                                .is_some_and(|u| u > sched_idx)
                    })
                }
            {
                primary_root_for_class[rc.0 as usize] = Some((dst_vreg, orig_pos));
            } else {
                if is_vec128[dst_vreg.0 as usize] && emit_rows.vec.copy_128.is_none() {
                    return None;
                }
                internal_outputs.push((rc, dst_vreg, orig_pos));
            }
        }

        // A later external source can overlap an earlier output. Preserve the
        // sources before writing any such outputs. A repeated input also needs
        // one preservation copy, shared across all its destinations.
        let needs_ext_scratch =
            external_copies
                .iter()
                .enumerate()
                .any(|(index, &(_, _, position))| {
                    external_copies[index + 1..].iter().any(|&(source, _, _)| {
                        scratch
                            .orig_last_ext_use_at(source.0 as usize)
                            .is_some_and(|last| last <= position)
                    })
                });
        let mut preserved = Vec::new();
        for (index, &(source, _, _)) in external_copies.iter().enumerate() {
            if (needs_ext_scratch
                || external_copies[index + 1..]
                    .iter()
                    .any(|&(later, _, _)| later == source))
                && !preserved.iter().any(|&(prior, _)| prior == source)
            {
                preserved.push((source, None));
            }
        }
        // Only search for a new order if the current one needs a temporary.
        // Materialize each class in its first output and fan out from there.
        // Defer cyclic writes. Oversized regions keep the plan above.
        let mut direct = if !preserved.is_empty()
            || internal_outputs
                .iter()
                .any(|&(class, _, _)| primary_root_for_class[class.0 as usize].is_none())
        {
            placement::schedule_with_policy(
                model.search,
                &eg,
                &dp,
                schedule,
                &scratch.live_out_vregs,
                &scratch.root_classes,
                model.arch,
                |node| {
                    if !emit_rows.can_emit_node(node, &scratch.region_live_units) {
                        return None;
                    }
                    prices.borrow_mut().node_bytes(&eg, emit_rows, node)
                },
                |class, source| {
                    let last_use = scratch.orig_last_ext_use_at(source.0 as usize)?;
                    // The class also carries singleton ranges and folded facts
                    // proved during saturation, beyond literal producers.
                    let literal = eg.const_val(class).filter(|&value| {
                        let node = ENode::Const(value);
                        // A larger encoding costs at least as much as saving
                        // the input. Use the encoder for shifted and inverted
                        // immediates too, independent of the source width.
                        let bytes = match model.arch {
                            Architecture::X86_64 => 5,
                            Architecture::Aarch64 => 4,
                            Architecture::Alpha
                            | Architecture::Riscv64
                            | Architecture::Wasm32
                            | Architecture::Wasm64 => {
                                return false;
                            }
                        };
                        model.node_latency(node) == 1
                            && emit_rows.can_emit_node(node, &scratch.region_live_units)
                            && prices.borrow_mut().node_bytes(&eg, emit_rows, node) == Some(bytes)
                    });
                    Some((last_use, literal))
                },
            )
        } else {
            None
        };
        // Placement can replace a computation (or an external input via a
        // rematerialized literal) and discard private producers. Charge just
        // the surviving work.
        let mut new_cycles: u32 = 0;
        let mut new_inst_count: usize = 0;
        let original_cost_count = scratch.simd_costs.len();
        for &class in direct
            .as_ref()
            .map_or(schedule, |plan| plan.order.as_slice())
        {
            let best = eg.node(dp.class_cost(&eg, class)?.best_node);
            let emitted_node = direct
                .as_ref()
                .and_then(|plan| plan.replacement(&eg, class))
                .unwrap_or(best);
            if matches!(emitted_node, ENode::External(_) | ENode::ExternalVec(_)) {
                continue;
            }
            let operation = model.node_cost(emitted_node);
            new_cycles = new_cycles.saturating_add(operation.latency);
            if vector_region {
                scratch.simd_costs.push(operation);
            }
            new_inst_count += 1;
        }
        if let Some(placement) = &direct {
            external_copies.clear();
            internal_outputs.clear();
            preserved.clear();
            primary_root_for_class.fill(None);
            for (&class, &(destination, position)) in
                scratch.root_classes.iter().zip(&scratch.live_out_vregs)
            {
                let primary = &mut primary_root_for_class[class.0 as usize];
                if placement.deferred[class.0 as usize] || primary.is_some() {
                    internal_outputs.push((class, destination, position));
                } else {
                    *primary = Some((destination, position));
                }
            }
        }
        // Preserve the original virtual register, instruction ID, and provenance for
        // any region-internal operand of a checked-arithmetic instruction so
        // `FactTransportAccounting` can verify both operands against Stage 04.
        scratch.checked_operand_for_class.clear();
        scratch.checked_operand_for_class.resize(class_count, None);
        let checked_operand_for_class = &mut scratch.checked_operand_for_class;
        if !checked_arithmetic.is_empty() {
            for &(_, orig_pos, ..) in &checked_arithmetic {
                for operand_reg in region[orig_pos].vreg_uses() {
                    let raw_class = scratch.vreg_to_class[operand_reg.0 as usize];
                    if raw_class == NO_REGION_POS {
                        continue;
                    }
                    let operand_class = eg.find_const(EClassId(raw_class));
                    if primary_root_for_class[operand_class.0 as usize].is_some()
                        || checked_operand_for_class[operand_class.0 as usize].is_some()
                    {
                        continue;
                    }
                    if let Some(def_pos) = region[..orig_pos].iter().rposition(|inst| {
                        inst.operands.last().is_some_and(|op| {
                            op.access.writes() && op.virtual_register == operand_reg
                        })
                    }) {
                        checked_operand_for_class[operand_class.0 as usize] =
                            Some((operand_reg, def_pos));
                    }
                }
            }
        }
        // Count every copy emitted directly in the schedule loop below,
        // including deferred saves, primary outputs, and checked-arithmetic
        // operand restorations.
        let mut direct_copies = 0usize;
        for &c in direct
            .as_ref()
            .map_or(schedule, |plan| plan.order.as_slice())
        {
            let root = eg.find_const(c);
            let best = eg.node(dp.class_cost(&eg, root)?.best_node);
            let node = direct
                .as_ref()
                .and_then(|plan| plan.replacement(&eg, root))
                .unwrap_or(best);
            if let ENode::External(source) | ENode::ExternalVec(source) = node {
                let v = direct
                    .as_ref()
                    .and_then(|plan| plan.inputs[root.0 as usize])
                    .unwrap_or(source);
                if direct
                    .as_ref()
                    .is_some_and(|plan| plan.deferred[root.0 as usize])
                    || primary_root_for_class[root.0 as usize]
                        .or(checked_operand_for_class[root.0 as usize])
                        .is_some_and(|(destination, _)| destination != v)
                {
                    direct_copies += 1;
                }
            }
        }
        let extra_copies =
            external_copies.len() + internal_outputs.len() + preserved.len() + direct_copies;
        let total_new_insts = new_inst_count + extra_copies;
        // A region can mix scalar and SIMD outputs. Charge each actual copy
        // in its own register bank, including temporary saves and late copies.
        let mut copy_cycles = 0u32;
        let mut build_copy = |vector: bool, source, destination, id, provenance| {
            if vector {
                copy_cycles = copy_cycles.saturating_add(model.table.simd.copy.latency);
                emit_rows.build_vec_copy(source, destination, id, provenance)
            } else {
                copy_cycles = copy_cycles.saturating_add(1);
                Some(emit_rows.build_copy(source, destination, id, provenance))
            }
        };

        // Pricing the emitted rows includes deferred copies, rematerialized
        // literals and temporary saves. Keep the proposal private until it wins.
        let mut proposed_instruction = *next_inst_id;
        let mut proposed_register = *next_vreg_id;
        let mut proposed_registers = Vec::new();

        // Track which original region instructions have already had their
        // provenance carried onto an emitted instruction so folded-away
        // instructions are merged exactly once without double-counting work
        // settlements from preserved live-out instructions.
        scratch.preserved_orig_pos.clear();
        scratch.preserved_orig_pos.resize(region.len(), false);
        let preserved_orig_pos = &mut scratch.preserved_orig_pos;

        // Emit instructions in Sethi-Ullman schedule order!
        // The same selected home serves early users and the first output
        // copy. Once materialized, later users read that destination.
        let mut class_vreg = direct.as_mut().map_or_else(
            || {
                scratch.class_vreg_buf.clear();
                scratch.class_vreg_buf.resize(class_count, None);
                std::mem::take(&mut scratch.class_vreg_buf)
            },
            |placement| std::mem::take(&mut placement.inputs),
        );

        let mut emitted: Vec<SelectedInstruction> = Vec::with_capacity(total_new_insts);

        for &c in direct
            .as_ref()
            .map_or(schedule, |placement| placement.order.as_slice())
        {
            let root = eg.find_const(c);
            let cost = dp.class_cost(&eg, root)?;
            // Emit the same alternatives whose dependencies and write
            // hazards determined the order.
            let node = direct
                .as_ref()
                .and_then(|placement| placement.replacement(&eg, root))
                .unwrap_or_else(|| eg.node(cost.best_node));
            if let ENode::External(source) | ENode::ExternalVec(source) = node {
                let v = class_vreg[root.0 as usize].unwrap_or(source);
                class_vreg[root.0 as usize] = Some(v);
                if direct
                    .as_ref()
                    .is_some_and(|placement| placement.deferred[root.0 as usize])
                {
                    let id = alloc_inst_id(&mut proposed_instruction);
                    let vector = is_vec128[v.0 as usize];
                    let register_class = if vector {
                        emit_rows.vec128_class?
                    } else {
                        gpr64_class
                    };
                    let temporary = alloc_scratch_vreg(
                        &mut proposed_register,
                        register_class,
                        vector,
                        id,
                        &mut proposed_registers,
                    );
                    let provenance = SelectedInstructionProvenance::default();
                    emitted.push(build_copy(vector, v, temporary, id, provenance)?);
                    class_vreg[root.0 as usize] = Some(temporary);
                } else if let Some((destination, position)) = primary_root_for_class
                    [root.0 as usize]
                    .or(checked_operand_for_class[root.0 as usize])
                    && destination != v
                {
                    let original = &region[position];
                    let provenance = original.provenance.clone();
                    emitted.push(build_copy(
                        is_vec128[destination.0 as usize],
                        v,
                        destination,
                        original.id,
                        provenance,
                    )?);
                    preserved_orig_pos[position] = true;
                    class_vreg[root.0 as usize] = Some(destination);
                }
                continue;
            }

            let (dst_vreg, inst_id, prov, orig_pos_opt) =
                if let Some((root_vreg, orig_pos)) = primary_root_for_class[root.0 as usize] {
                    let orig = &region[orig_pos];
                    (root_vreg, orig.id, orig.provenance.clone(), Some(orig_pos))
                } else if let Some((operand_vreg, orig_pos)) =
                    checked_operand_for_class[root.0 as usize]
                {
                    let orig = &region[orig_pos];
                    (
                        operand_vreg,
                        orig.id,
                        orig.provenance.clone(),
                        Some(orig_pos),
                    )
                } else {
                    let id = alloc_inst_id(&mut proposed_instruction);
                    let v = match node.reg_class() {
                        RegFileClass::Gpr => alloc_scratch_vreg(
                            &mut proposed_register,
                            gpr64_class,
                            false,
                            id,
                            &mut proposed_registers,
                        ),
                        RegFileClass::Vec128 => alloc_scratch_vreg(
                            &mut proposed_register,
                            emit_rows.vec128_class?,
                            true,
                            id,
                            &mut proposed_registers,
                        ),
                    };
                    (v, id, SelectedInstructionProvenance::default(), None)
                };

            let mut inst = emit_rows.build_instruction(node, dst_vreg, inst_id, prov, |child| {
                class_vreg[eg.find_const(child).0 as usize]
            })?;
            if let Some(orig_pos) = orig_pos_opt {
                preserved_orig_pos[orig_pos] = true;
            }
            if !checked_arithmetic.is_empty() {
                let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < root.0);
                let primary_pos = primary_root_for_class[root.0 as usize].map(|(_, pos)| pos);
                // Reserve each deferred output's proof for its own emission.
                // A scratch computation must never spend that occurrence twice.
                let mut preferred = None;
                for &(result, position, checked, obligation, accepted_fact) in
                    &checked_arithmetic[start..]
                {
                    if result != root {
                        break;
                    }
                    let destination = region[position].operands.last()?.virtual_register.0 as usize;
                    if primary_pos != Some(position)
                        && (preferred.is_some()
                            || total_uses[destination] > scratch.internal_uses[destination])
                    {
                        continue;
                    }
                    if let Some(kind) =
                        checked_arithmetic_kind(&eg, checked, node, obligation, accepted_fact)
                    {
                        preferred = Some((position, kind));
                        if primary_pos == Some(position) {
                            break;
                        }
                    }
                }
                if let Some((position, kind)) = preferred {
                    inst.kind = kind;
                    let source_provenance = &region[position].provenance;
                    if !preserved_orig_pos[position] {
                        merge_provenance_into(&mut inst.provenance, source_provenance);
                        preserved_orig_pos[position] = true;
                    }
                    if let Some(inlined_machine) = source_provenance.inlined_machine() {
                        inst.provenance.set_inlined_machine(inlined_machine);
                        inst.provenance.set_inlined_call_chain(
                            source_provenance.inlined_call_chain().to_vec(),
                        );
                    } else if inst.provenance.inlined_machine().is_some()
                        || !inst.provenance.inlined_call_chain().is_empty()
                    {
                        let inlined_obligations = inst.provenance.inlined_obligations().to_vec();
                        let mut cleared = SelectedInstructionProvenance::from_data(
                            inst.provenance.as_data().clone(),
                        );
                        cleared.extend_inlined_obligations(inlined_obligations);
                        inst.provenance = cleared;
                    }
                    #[cfg(feature = "dag-bytes")]
                    if let Some(capture) = capture.as_deref_mut() {
                        capture.transport(position);
                    }
                }
            }
            class_vreg[root.0 as usize] = Some(dst_vreg);
            emitted.push(inst);
        }

        // Emit CopyI64 for any live-out root that simplified to an external vreg
        // or shares its canonical e-class with another live-out root.
        // Emit copies reading external vregs first (using a scratch if an external
        // vreg is copied to multiple live-out roots or an earlier live-out copy
        // would overlap a later external source) so no live-out root overlaps an
        // external register that died earlier in the original region.
        let mut deferred_ext_copies: Vec<(VirtualRegisterId, VirtualRegisterId, usize)> =
            Vec::new();
        for (src_vreg, dst_vreg, orig_pos) in external_copies {
            let slot = preserved.iter_mut().find(|(source, _)| *source == src_vreg);
            let mut actual_src = slot.as_ref().and_then(|entry| entry.1);
            if let Some((_, register)) = slot
                && actual_src.is_none()
            {
                let id = alloc_inst_id(&mut proposed_instruction);
                let scratch = if is_vec128[dst_vreg.0 as usize] {
                    alloc_scratch_vreg(
                        &mut proposed_register,
                        emit_rows.vec128_class?,
                        true,
                        id,
                        &mut proposed_registers,
                    )
                } else {
                    alloc_scratch_vreg(
                        &mut proposed_register,
                        gpr64_class,
                        false,
                        id,
                        &mut proposed_registers,
                    )
                };
                emitted.push(build_copy(
                    is_vec128[dst_vreg.0 as usize],
                    src_vreg,
                    scratch,
                    id,
                    SelectedInstructionProvenance::default(),
                )?);
                *register = Some(scratch);
                actual_src = Some(scratch);
            }
            if let Some(scratch) = actual_src
                && needs_ext_scratch
            {
                deferred_ext_copies.push((scratch, dst_vreg, orig_pos));
                continue;
            }
            let resolved_src = actual_src.unwrap_or(src_vreg);
            let orig = &region[orig_pos];
            let prov = orig.provenance.clone();
            emitted.push(build_copy(
                is_vec128[dst_vreg.0 as usize],
                resolved_src,
                dst_vreg,
                orig.id,
                prov,
            )?);
            preserved_orig_pos[orig_pos] = true;
        }
        for (class, destination, position) in internal_outputs {
            let mut emitted_exact = false;
            if !checked_arithmetic.is_empty()
                && let Some(class_cost) = dp.class_cost(&eg, class)
            {
                let selected_node = eg.node(class_cost.best_node);
                let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
                for &(result, entry_pos, checked, obligation, accepted_fact) in
                    &checked_arithmetic[start..]
                {
                    if result != class {
                        break;
                    }
                    if entry_pos != position {
                        continue;
                    }
                    if let Some(kind) = checked_arithmetic_kind(
                        &eg,
                        checked,
                        selected_node,
                        obligation,
                        accepted_fact,
                    ) {
                        let orig = &region[position];
                        let prov = orig.provenance.clone();
                        if let Some(mut exact_inst) = emit_rows.build_instruction(
                            selected_node,
                            destination,
                            orig.id,
                            prov,
                            |child| class_vreg[eg.find_const(child).0 as usize],
                        ) {
                            exact_inst.kind = kind;
                            #[cfg(feature = "dag-bytes")]
                            if let Some(capture) = capture.as_deref_mut() {
                                capture.transport(position);
                            }
                            // Keep the existing scalar rematerialization charge.
                            new_cycles = new_cycles.saturating_add(1);
                            emitted.push(exact_inst);
                            preserved_orig_pos[position] = true;
                            emitted_exact = true;
                            break;
                        }
                    }
                }
            }
            if !emitted_exact {
                deferred_ext_copies.push((class_vreg[class.0 as usize]?, destination, position));
            }
        }
        for (src_vreg, dst_vreg, orig_pos) in deferred_ext_copies {
            let orig = &region[orig_pos];
            let prov = orig.provenance.clone();
            emitted.push(build_copy(
                is_vec128[dst_vreg.0 as usize],
                src_vreg,
                dst_vreg,
                orig.id,
                prov,
            )?);
            preserved_orig_pos[orig_pos] = true;
        }
        for (pos, inst) in region.iter().enumerate() {
            if preserved_orig_pos[pos] || inst.provenance.is_empty() {
                continue;
            }
            let host = emitted.first_mut()?;
            merge_provenance_into(&mut host.provenance, &inst.provenance);
        }

        let new_cycles = new_cycles.saturating_add(copy_cycles);
        debug_assert_eq!(emitted.len(), total_new_insts);
        // Use real placements on both sides. The schedule before placement
        // cannot account for all copies or their additional live ranges.
        let bottleneck = if vector_region {
            let needed = vreg_cap.max(proposed_register as usize);
            if scratch.peak_rem_uses.len() < needed {
                scratch.peak_rem_uses.resize(needed, 0);
            }
            let (original, proposed) = scratch.simd_costs.split_at(original_cost_count);
            let mut score = |instructions: &[SelectedInstruction], costs: &[dp_extract::OpCost]| {
                dp_extract::placed_score(
                    model,
                    instructions,
                    costs,
                    &scratch.live_out_vregs,
                    &mut scratch.peak_rem_uses,
                )
            };
            score(&emitted, proposed)?.cmp(&score(region, original)?)
        } else if model.arch == Architecture::X86_64
            && scratch.touched_vregs.len() + proposed_registers.len()
                > usize::from(model.target_reg_budget)
            && scratch
                .touched_vregs
                .iter()
                .all(|&register| !is_vec128[register as usize])
        {
            let needed = vreg_cap.max(proposed_register as usize);
            if scratch.peak_rem_uses.len() < needed {
                scratch.peak_rem_uses.resize(needed, 0);
            }
            let mut pressure = |instructions: &[SelectedInstruction]| {
                dp_extract::placed_gpr_pressure(
                    model,
                    instructions,
                    &scratch.live_out_vregs,
                    &mut scratch.peak_rem_uses,
                )
            };
            pressure(&emitted)?.cmp(&pressure(region)?)
        } else {
            std::cmp::Ordering::Equal
        };
        let mut wins_tie = || {
            if new_cycles != baseline_cycles {
                return new_cycles < baseline_cycles;
            }
            if total_new_insts != region.len() {
                return total_new_insts < region.len();
            }
            if !preserved.is_empty() || direct.is_some() || direct_copies > 0 {
                return false;
            }
            // The graph peak does not account for scratch or direct-copy lifetimes.
            let old_peak = region_peak_live_regs(
                region,
                vreg_cap,
                &scratch.defined_in_region,
                &scratch.live_out_vregs,
                &mut scratch.peak_rem_uses,
                &mut scratch.peak_live,
            );
            schedule_peak_live_regs(&eg, &dp, schedule, &scratch.root_classes) < old_peak
        };
        let lowered_bool_select = region.len() == 1
            && emitted.len() == 1
            && matches!(region[0].kind, SelectedInstructionKind::SelectI64 { .. })
            && selected_instructions::SelectI64Condition::from_materialize_boolean(emitted[0].kind)
                .is_some();
        let improved = if lowered_bool_select {
            true
        } else {
            match bottleneck {
                std::cmp::Ordering::Less => true,
                std::cmp::Ordering::Greater => false,
                std::cmp::Ordering::Equal => match prices
                    .get_mut()
                    .sequence_bytes(model.arch, region)
                    .zip(prices.get_mut().sequence_bytes(model.arch, &emitted))
                {
                    Some((before, after)) if before != after => after < before,
                    _ => wins_tie(),
                },
            }
        };
        #[cfg(feature = "dag-trial")]
        let improved = scratch.decision.as_ref().map_or(improved, |control| {
            control.inspect(model.arch, region, &emitted, improved)
        });
        if !improved {
            return None;
        }
        copy_validation::check(region, &emitted, total_uses, known_consts, emit_rows)?;
        *next_inst_id = proposed_instruction;
        *next_vreg_id = proposed_register;
        new_scratch_vregs.extend(proposed_registers);
        Some((emitted, i64::from(baseline_cycles) - i64::from(new_cycles)))
    })();
    scratch.egraph = eg;
    scratch.saturate_scratch = saturate_scratch_slot;
    scratch.dp_scratch = dp_scratch_slot;
    scratch.dp_schedule = dp_schedule_slot;
    scratch.dp_emitted = dp_emitted_slot;
    scratch.class_sched_pos = class_sched_pos_slot;
    scratch.primary_root_for_class = primary_root_slot;
    result
}

/// Measures peak live registers inside the original instruction sequence of a pure region.
fn region_peak_live_regs(
    region: &[SelectedInstruction],
    vreg_cap: usize,
    defined_in_region: &[bool],
    live_out_vregs: &[(VirtualRegisterId, usize)],
    rem_uses: &mut [u32],
    live: &mut [bool],
) -> usize {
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
pub(super) fn schedule_peak_live_regs(
    eg: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let n = eg.class_count();
    let mut is_computed = vec![false; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c)
            && !matches!(
                eg.node(cost.best_node),
                ENode::External(_) | ENode::ExternalVec(_)
            )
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
