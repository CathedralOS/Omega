// Builds, saturates, extracts, places, and emits a single maximal pure
// expression region for `aegraph`, committing only when the proposal improves cost.

use super::MAX_SATURATION_ITERS;
#[cfg(feature = "dag-bytes")]
use super::byte_capture;
use super::byte_cost;
use super::copy_validation;
use super::dp_extract::{self, DpExtraction, TargetCostModel};
use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use super::emit_rows::{
    EmitRows, alloc_inst_id, alloc_scratch_vreg, checked_arithmetic_kind, integer_value_to_u64,
    merge_provenance_into,
};
use super::placement;
use super::rewrites::{self, KnownFlagOutcome};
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

#[derive(Clone, Copy)]
struct RegionVregSlot {
    internal_uses: u32,
    defined_in_region: bool,
    register_to_class: u32,
    original_last_external_use: u32,
    new_last_external_use: u32,
    peak_live: bool,
}

impl Default for RegionVregSlot {
    fn default() -> Self {
        Self {
            internal_uses: 0,
            defined_in_region: false,
            register_to_class: NO_REGION_POS,
            original_last_external_use: NO_REGION_POS,
            new_last_external_use: NO_REGION_POS,
            peak_live: false,
        }
    }
}

#[derive(Clone, Copy)]
struct RegionClassSlot {
    schedule_position: u32,
    // The first occurrence's right operand can become a folded x86 memory source.
    original_right_class: u32,
    // The image fixup needs the original operation on the address itself.
    image_origin: u32,
    primary_root: Option<(VirtualRegisterId, usize)>,
    checked_operand: Option<(VirtualRegisterId, usize)>,
}

impl Default for RegionClassSlot {
    fn default() -> Self {
        Self {
            schedule_position: NO_REGION_POS,
            original_right_class: NO_REGION_POS,
            image_origin: NO_REGION_POS,
            primary_root: None,
            checked_operand: None,
        }
    }
}

/// Hoisted per-function scratch buffers reused across all pure regions, resetting
/// only the `touched_vregs` indices in O(|region|) instead of O(virtual_register_capacity) per region.
pub(super) struct RegionScratch {
    vregs: Vec<RegionVregSlot>, // Per-vreg region tracking, class map, external last-use, and peak-liveness flags.
    peak_remaining_uses: Vec<u32>, // Scratch remaining-use / SIMD tail buffer reused across regions.
    simd_costs: Vec<dp_extract::OpCost>, // Original followed by proposed arithmetic `OpCost`s for `placed_score`.
    touched_vregs: Vec<u32>, // Vregs dirtied in this region so `reset_touched` stays O(|region|).
    pub(super) live_out_vregs: Vec<(VirtualRegisterId, usize)>, // `(dst_vreg, orig_pos)` pairs live past the region.
    used_external_registers: Vec<VirtualRegisterId>, // External vregs read by the original region.
    pub(super) root_classes: Vec<EClassId>, // Canonical e-classes corresponding 1:1 with `live_out_vregs`.
    pub(super) region_live_units: Vec<RegisterUnitId>, // Implicit physical units live across this region (e.g. flags).
    egraph: AeGraph, // Recycled per-region e-graph arena (zero allocs after warmup).
    saturate_scratch: rewrites::SaturateScratch,
    dp_scratch: dp_extract::DpScratch,
    dp_schedule: Vec<EClassId>,
    dp_emitted: Vec<bool>,
    classes: Vec<RegionClassSlot>,
    class_register_buffer: Vec<Option<VirtualRegisterId>>,
}

impl RegionScratch {
    pub(super) fn new(virtual_register_capacity: usize) -> Self {
        Self {
            vregs: vec![RegionVregSlot::default(); virtual_register_capacity],
            peak_remaining_uses: vec![0u32; virtual_register_capacity],
            simd_costs: Vec::new(),
            touched_vregs: Vec::new(),
            live_out_vregs: Vec::new(),
            used_external_registers: Vec::new(),
            root_classes: Vec::new(),
            region_live_units: Vec::new(),
            egraph: AeGraph::empty(),
            saturate_scratch: rewrites::SaturateScratch::default(),
            dp_scratch: dp_extract::DpScratch::default(),
            dp_schedule: Vec::new(),
            dp_emitted: Vec::new(),
            classes: Vec::new(),
            class_register_buffer: Vec::new(),
        }
    }

    pub(super) fn prepare(&mut self, virtual_register_capacity: usize) {
        if self.vregs.len() < virtual_register_capacity {
            self.vregs
                .resize(virtual_register_capacity, RegionVregSlot::default());
        }
        if self.peak_remaining_uses.len() < virtual_register_capacity {
            self.peak_remaining_uses
                .resize(virtual_register_capacity, 0u32);
        }
        self.region_live_units.clear();
    }

    #[inline]
    fn vreg_class_at(&self, index: usize) -> Option<EClassId> {
        self.vregs
            .get(index)
            .map(|slot| slot.register_to_class)
            .filter(|&id| id != NO_REGION_POS)
            .map(EClassId)
    }

    #[inline]
    pub(super) fn orig_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.vregs
            .get(index)
            .map(|slot| slot.original_last_external_use)
            .filter(|&position| position != NO_REGION_POS)
            .map(|position| position as usize)
    }

    #[inline]
    fn new_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.vregs
            .get(index)
            .map(|slot| slot.new_last_external_use)
            .filter(|&position| position != NO_REGION_POS)
            .map(|position| position as usize)
    }

    fn reset_touched(&mut self) {
        for raw in self.touched_vregs.drain(..) {
            let register_index = raw as usize;
            self.vregs[register_index] = RegionVregSlot::default();
            self.peak_remaining_uses[register_index] = 0;
        }
        self.live_out_vregs.clear();
        self.used_external_registers.clear();
        self.root_classes.clear();
        self.simd_costs.clear();
    }
}

#[cfg(not(feature = "dag-bytes"))]
pub(super) fn is_irreducible_single_inst(
    instruction: &SelectedInstruction,
    virtual_register_capacity: usize,
    total_uses: &[u32],
    known_consts: &[Option<u64>],
    entry_ranges: &[Option<operation_evidence::value_ranges::ValueRange>],
    is_vec128: &[bool],
    model: &TargetCostModel,
) -> bool {
    let Some(destination) = instruction.operands.last() else {
        return false;
    };
    let destination_index = destination.virtual_register.0 as usize;
    if destination_index >= virtual_register_capacity || total_uses[destination_index] == 0 {
        return false;
    }
    let input_count = instruction.operands.len() - 1;
    let inputs = &instruction.operands[..input_count];
    let inputs_plain = inputs.iter().all(|operand| {
        let register_index = operand.virtual_register.0 as usize;
        register_index < virtual_register_capacity
            && !is_vec128[register_index]
            && known_consts[register_index].is_none()
            && entry_ranges[register_index].is_none()
    });
    if !inputs_plain {
        return false;
    }
    let distinct_inputs = match inputs {
        [first, second] => first.virtual_register != second.virtual_register,
        [] | [_] => true,
        _ => false,
    };
    if !distinct_inputs {
        return false;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            !(model.arch == target::Architecture::X86_64 && integer_value_to_u64(value) == Some(0))
        }
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32 => true,
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => offset != 0,
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
            integer_value_to_u64(immediate).is_some_and(|immediate_value| immediate_value != 0)
        }
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::BitwiseAndI64
        | SelectedInstructionKind::BitwiseOrI64
        | SelectedInstructionKind::BitwiseXorI64
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::ExactMultiplyI64 { .. } => true,
        _ => false,
    }
}

#[derive(Clone, Copy)]
pub(super) struct RegionContext<'a> {
    pub(super) known_flags: Option<KnownFlagOutcome>,
    pub(super) virtual_register_capacity: usize,
    pub(super) total_uses: &'a [u32],
    pub(super) known_consts: &'a [Option<u64>],
    pub(super) entry_ranges: &'a [Option<operation_evidence::value_ranges::ValueRange>],
    pub(super) entry_range_lanes: Option<&'a [super::egraph::VectorLaneWidth]>,
    pub(super) is_vec128: &'a [bool],
    pub(super) banks: &'a [Option<RegFileClass>],
    pub(super) features: selected_instruction_analyses::AvailableFeatures,
    pub(super) emit_rows: &'a EmitRows<'a>,
    pub(super) model: &'a TargetCostModel,
    pub(super) gpr64_class: RegisterClassId,
}

impl RegionScratch {
    pub(super) fn optimize_pure_region(
        &mut self,
        region: &[SelectedInstruction],
        context: RegionContext<'_>,
        (next_inst_id, next_vreg_id): (&mut u32, &mut u32),
        new_scratch_vregs: &mut Vec<VirtualRegister>,
        #[cfg(feature = "dag-bytes")] mut capture: Option<&mut byte_capture::Capture>,
    ) -> Option<(Vec<SelectedInstruction>, i64)> {
        let scratch = self;
        let RegionContext {
            known_flags,
            virtual_register_capacity,
            total_uses,
            known_consts,
            entry_ranges,
            entry_range_lanes,
            is_vec128,
            banks,
            features,
            emit_rows,
            model,
            gpr64_class,
        } = context;
        // A live implicit result must survive even when algebra eliminates
        // the explicit result or makes a different instruction cheaper.
        if region.len() >= NO_REGION_POS as usize
            || region.iter().any(|row| {
                row.clobbers
                    .iter()
                    .any(|unit| scratch.region_live_units.contains(unit))
            })
        {
            return None;
        }
        scratch.reset_touched();

        let bank = |register: VirtualRegisterId| {
            banks[register.0 as usize].expect("admitted register bank")
        };
        let register_class = |bank| match bank {
            RegFileClass::Gpr => Some(gpr64_class),
            RegFileClass::Vec128 => emit_rows.vec128_class,
            RegFileClass::Vec256 => emit_rows.vec256_class,
            RegFileClass::Vec512 => emit_rows.vec512_class,
            RegFileClass::Float32 | RegFileClass::Float64 => emit_rows.float_class,
        };
        // Count uses internal to this region so we know which defs are live-out.
        for inst in region {
            let destination = inst.operands[inst.operands.len() - 1].virtual_register;
            let destination_index = destination.0 as usize;
            if destination_index < virtual_register_capacity {
                scratch.touched_vregs.push(destination.0);
                scratch.vregs[destination_index].defined_in_region = true;
            }
            for operand in &inst.operands[..inst.operands.len() - 1] {
                let operand_index = operand.virtual_register.0 as usize;
                if operand_index < virtual_register_capacity {
                    scratch.touched_vregs.push(operand.virtual_register.0);
                    scratch.vregs[operand_index].internal_uses =
                        scratch.vregs[operand_index].internal_uses.saturating_add(1);
                }
            }
        }

        // Identify live-out roots (defined in region, used outside region).
        for (position, inst) in region.iter().enumerate() {
            let destination = inst.operands[inst.operands.len() - 1].virtual_register;
            let destination_index = destination.0 as usize;
            if total_uses[destination_index] > scratch.vregs[destination_index].internal_uses {
                scratch.live_out_vregs.push((destination, position));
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
            }) {
                #[cfg(feature = "dag-bytes")]
                if let Some(capture) = capture {
                    capture.empty();
                }
                copy_validation::check(region, &[], total_uses, known_consts, emit_rows)?;
                return Some((Vec::new(), 0));
            }
            return None;
        }
        #[cfg(not(feature = "dag-bytes"))]
        if region.len() == 1
            && is_irreducible_single_inst(
                &region[0],
                virtual_register_capacity,
                total_uses,
                known_consts,
                entry_ranges,
                is_vec128,
                model,
            )
        {
            return None;
        }

        // Recycle AeGraph across pure regions so steady-state regions make zero heap allocs.
        let estimated_nodes = region.len().saturating_mul(2).max(16);
        let mut graph = std::mem::replace(&mut scratch.egraph, AeGraph::empty());
        graph.reset_for(estimated_nodes);
        let mut saturate_scratch_slot = std::mem::take(&mut scratch.saturate_scratch);
        let mut dp_scratch_slot = std::mem::take(&mut scratch.dp_scratch);
        let mut dp_schedule_slot = std::mem::take(&mut scratch.dp_schedule);
        let mut dp_emitted_slot = std::mem::take(&mut scratch.dp_emitted);
        let mut classes_slot = std::mem::take(&mut scratch.classes);
        let result = (|| -> Option<(Vec<SelectedInstruction>, i64)> {
            let register_to_class = &mut scratch.vregs;

            // Treat GPR broadcast sources as inputs to the SIMD schedule,
            // never as scalar materializations to hoist into it.
            let vector_region = model.prices_simd()
                && region.iter().all(|instruction| {
                    instruction.operands.last().is_some_and(|destination| {
                        bank(destination.virtual_register) != RegFileClass::Gpr
                    })
                });
            let get_or_external = |graph: &mut AeGraph,
                                   register_to_class: &mut [RegionVregSlot],
                                   register: VirtualRegisterId|
             -> EClassId {
                let register_index = register.0 as usize;
                if register_to_class[register_index].register_to_class != NO_REGION_POS {
                    return graph.find(EClassId(
                        register_to_class[register_index].register_to_class,
                    ));
                }
                let leaf = match bank(register) {
                    RegFileClass::Gpr => ENode::External(register),
                    RegFileClass::Vec128 => ENode::ExternalVec(register),
                    other @ (RegFileClass::Vec256
                    | RegFileClass::Vec512
                    | RegFileClass::Float32
                    | RegFileClass::Float64) => ENode::ExternalBank(register, other),
                };
                let class = graph.add(leaf);
                if !vector_region
                    && bank(register) == RegFileClass::Gpr
                    && let Some(value) = known_consts[register_index]
                {
                    graph.add_equivalent(class, ENode::Const(value));
                }
                if (!vector_region || is_vec128[register_index])
                    && let Some(range) = entry_ranges[register_index]
                {
                    let lane = entry_range_lanes
                        .and_then(|lanes| lanes.get(register_index).copied())
                        .unwrap_or(super::egraph::VectorLaneWidth::Any);
                    graph.refine_value_range_with_lane(class, range, lane);
                }
                let canon = graph.find(class);
                register_to_class[register_index].register_to_class = canon.0;
                canon
            };

            // Baseline cost of the unoptimized region (sum of latencies of instructions
            // currently in the region).
            let mut baseline_cycles: u32 = 0;
            let mut checked_arithmetic = Vec::new();
            for (original_position, inst) in region.iter().enumerate() {
                let destination = inst.operands[inst.operands.len() - 1].virtual_register;
                #[allow(clippy::wildcard_enum_match_arm)]
        // Only instructions admitted by `is_pure_aegraph_inst` enter this loop.
        let class = match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => {
                let constant = integer_value_to_u64(value)?;
                baseline_cycles =
                    baseline_cycles.saturating_add(model.node_latency(ENode::Const(constant)));
                graph.add(ENode::Const(constant))
            }
            SelectedInstructionKind::CopyI64 => {
                baseline_cycles = baseline_cycles.saturating_add(1);
                get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. } => {
                use SelectedInstructionKind as Kind;
                let left =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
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
                let result = graph.add(node);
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
                    checked_arithmetic.push((result, original_position, node, obligation, accepted_fact));
                }
                result
            }
            SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. } => {
                let source =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let (node, register_form) = match inst.kind {
                    SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
                        let literal = graph.add(ENode::Const(offset as i64 as u64));
                        (ENode::AddImm(source, offset), ENode::Add(source, literal))
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = graph.add(ENode::Const(value));
                        (
                            ENode::AddImm(source, i32::try_from(value).ok()?),
                            ENode::Add(source, literal),
                        )
                    }
                    SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = graph.add(ENode::Const(value));
                        (
                            ENode::SubImm(source, u32::try_from(value).ok()?),
                            ENode::Sub(source, literal),
                        )
                    }
                    _ => return None,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                // An earlier scalar fold must not hide the register alternative.
                let class = graph.add(node);
                graph.add_equivalent(class, register_form);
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
                        original_position,
                        register_form,
                        obligation,
                        accepted_fact,
                    ));
                }
                graph.find(class)
            }
            SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
                let base =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let index =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::AddShiftedLeft { base, index, shift };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ShiftedAluI64 {
                op: operation,
                shift_kind,
                shift,
            } => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::ShiftedAlu {
                    op: operation,
                    dir: shift_kind,
                    lhs,
                    rhs,
                    shift,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::MultiplyAddI64 => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::Madd { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::ShlImm(operand, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::ShrUImm(operand, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                let input =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let field = ENode::ExtractBits(input, shift, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(field));
                graph.add(field)
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::ShrSImm(operand, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::BitwiseAndI64 => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::And(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::BitwiseOrI64 => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::Or(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::BitwiseXorI64 => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::Xor(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::BitwiseNotI64 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Not(operand);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::AndMask(operand, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ZeroExtendU8 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Zext(operand, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ZeroExtendU16 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Zext(operand, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::ZeroExtendU32 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Zext(operand, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::SignExtendI8 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Sext(operand, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::SignExtendI16 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Sext(operand, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::SignExtendI32 => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::Sext(operand, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::SelectI64 { condition } => {
                let when_true = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let when_false = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::Select {
                    transform: None,
                    cond: condition,
                    true_val: when_true,
                    false_val: when_false,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMaterializeZero => {
                let node = ENode::VecZero;
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                baseline_cycles = baseline_cycles.saturating_add(model.table.simd.copy.latency);
                get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAddI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSubI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecMulI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecMulAddI16x8 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulSubI16x8Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let minuend =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecMulSubI16x8 { lhs, rhs, minuend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecSraI16x8(operand, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecNarrowI16x8ToU8x8Sat(operand);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecSraNarrowI16x8ToU8x8Sat(operand, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAddU32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSubI32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecMulI32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecMulAddI32x4 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulSubI32x4Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let minuend =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecMulSubI32x4 { lhs, rhs, minuend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAddF32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSubF32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecMulF32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let accumulator =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecFmaF32x4 { lhs, rhs, acc: accumulator };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAddF64x2(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSubF64x2(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecMulF64x2(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                let lhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let accumulator =
                    get_or_external(&mut graph, register_to_class, inst.operands[2].virtual_register);
                let node = ENode::VecFmaF64x2 { lhs, rhs, acc: accumulator };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecXorU64x2(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecXorU32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAndU32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecOrU32x4(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecAndI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecWidenU8x8ToI16x8(operand);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecWidenLowI16x8ToI32x4(operand);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecWidenHighI16x8ToI32x4(operand);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                let low = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let high = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecPackI32x4PairToI16x8Sat(low, high);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                let operand = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let node = ENode::VecSraI32x4(operand, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSatAddI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                let left = get_or_external(&mut graph, register_to_class, inst.operands[0].virtual_register);
                let right = get_or_external(&mut graph, register_to_class, inst.operands[1].virtual_register);
                let node = ENode::VecSatSubI16x8(left, right);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                graph.add(node)
            }
            kind => {
                let inputs = inst.operands.len().checked_sub(1)?;
                let mut children = [EClassId(0); 3];
                for (child, operand) in children.get_mut(..inputs)?.iter_mut().zip(inst.operands.iter()) {
                    *child = get_or_external(&mut graph, register_to_class, operand.virtual_register);
                }
                if matches!(kind, SelectedInstructionKind::PackedCopy256Reg | SelectedInstructionKind::PackedCopy512Reg) {
                    baseline_cycles = baseline_cycles.saturating_add(model.table.simd.copy.latency);
                    children[0]
                } else {
                    let node = graph.pure_node(kind, bank(destination), &children[..inputs])?;
                    baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                    graph.add(node)
                }
            }
        };
                // A single-definition word can first acquire a bound inside this
                // region. Refine its result class even when a bit-for-bit copy reuses
                // an existing class. Extensions have their own class, so their bounds
                // never transfer back to an unnormalized input. Packed facts bound lanes.
                let destination_index = destination.0 as usize;
                if vector_region
                    && !matches!(
                        inst.kind,
                        SelectedInstructionKind::PackedCopy128Reg
                            | SelectedInstructionKind::PackedCopy256Reg
                            | SelectedInstructionKind::PackedCopy512Reg
                    )
                {
                    // Before saturation each vector producer has exactly one form.
                    // Reuse its target price instead of decoding the selected row again.
                    let [original] = graph.class_nodes(class) else {
                        return None;
                    };
                    scratch
                        .simd_costs
                        .push(model.node_cost(graph.node(*original)));
                }
                if bank(destination) == RegFileClass::Gpr
                    && let Some(range) = entry_ranges[destination_index]
                {
                    graph.refine_value_range(class, range);
                }
                register_to_class[destination_index].register_to_class = class.0;
            }

            let mut caps = emit_rows.rewrite_caps(&scratch.region_live_units, known_flags);
            let supported = |kind| super::admission::features_allow(kind, emit_rows.arch, features);
            caps.has_sse_zero &= supported(SelectedInstructionKind::PackedSseMaterializeZero);
            caps.has_wide_zero &= supported(SelectedInstructionKind::PackedMaterializeZero256);
            caps.has_zmm_zero &= supported(SelectedInstructionKind::PackedMaterializeZero512);
            caps.has_vec_zero &= supported(SelectedInstructionKind::PackedMaterializeZero);
            let pre_saturation_nodes = graph.node_count();
            let saturation_changed =
                saturate_scratch_slot.saturate(&mut graph, caps, MAX_SATURATION_ITERS);
            #[cfg(not(feature = "dag-bytes"))]
            if region.len() == 1
                && !saturation_changed
                && graph.node_count() == pre_saturation_nodes
                && graph.all_canonical()
                && scratch.live_out_vregs.len() == 1
            {
                let root_raw =
                    scratch.vregs[scratch.live_out_vregs[0].0.0 as usize].register_to_class;
                if root_raw != NO_REGION_POS {
                    let root_class = EClassId(root_raw);
                    if graph.class_nodes(root_class).len() == 1
                        && graph.const_val(root_class).is_none()
                    {
                        return None;
                    }
                }
            }
            let _ = (pre_saturation_nodes, saturation_changed);
            #[cfg(feature = "dag-bytes")]
            if let Some(capture) = capture.as_deref_mut() {
                capture
                    .exact_positions
                    .extend(checked_arithmetic.iter().map(|entry| entry.1));
            }
            for (result, ..) in &mut checked_arithmetic {
                *result = graph.find_const(*result);
            }
            checked_arithmetic.sort_unstable_by_key(|&(result, original_position, ..)| {
                (result.0, original_position)
            });

            scratch
                .root_classes
                .extend(scratch.live_out_vregs.iter().map(|&(register, _)| {
                    let raw = scratch.vregs[register.0 as usize].register_to_class;
                    debug_assert_ne!(raw, NO_REGION_POS, "root defined");
                    graph.find_const(EClassId(raw))
                }));
            let mut prices = std::cell::RefCell::new(byte_cost::RegionPrices::with_schema(
                byte_cost::FastByteCostSchema::from_emit_rows(emit_rows),
            ));
            let dp = DpExtraction::solve_legal_roots_in(
                &graph,
                model,
                &scratch.root_classes,
                super::dp_extract::DpSolveCallbacks {
                    can_emit: |node| {
                        emit_rows.can_emit_form(&graph.forms, node, &scratch.region_live_units)
                    },
                    price: |node| prices.borrow_mut().node_bytes(&graph, emit_rows, node),
                    preserves_exact: |class: EClassId, node| {
                        if checked_arithmetic.is_empty() {
                            return true;
                        }
                        let start =
                            checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
                        let mut has_exact_entry = false;
                        for &(result, _, checked, obligation, accepted_fact) in
                            &checked_arithmetic[start..]
                        {
                            if result != class {
                                break;
                            }
                            has_exact_entry = true;
                            if checked_arithmetic_kind(
                                &graph,
                                checked,
                                node,
                                obligation,
                                accepted_fact,
                            )
                            .is_some()
                            {
                                return true;
                            }
                        }
                        !has_exact_entry
                    },
                },
                &mut dp_scratch_slot,
            )?;
            let schedule = dp.schedule_roots_into(
                &graph,
                &scratch.root_classes,
                &mut dp_schedule_slot,
                &mut dp_emitted_slot,
            );

            // Track original last use of external virtual registers so we never define a
            // live-out root early in the schedule while an external register that
            // originally died at or before that root's definition is still live.
            if schedule.len() >= NO_REGION_POS as usize {
                return None;
            }
            let class_count = graph.class_count();
            let classes = &mut classes_slot;
            classes.clear();
            classes.resize(class_count, RegionClassSlot::default());
            for (original_position, inst) in region.iter().enumerate() {
                if matches!(inst.kind, SelectedInstructionKind::ImageAddress { .. }) {
                    let destination = inst.operands.last()?.virtual_register;
                    let class = graph.find_const(scratch.vreg_class_at(destination.0 as usize)?);
                    classes[class.0 as usize].image_origin = original_position as u32;
                }
                // Hash-cons both operand orders, but preserve the selected order
                // for emission. Only the right source can fold a reload on x86.
                if inst.operands.len() == 3 && inst.kind.algebraic_properties().commutative {
                    let class_of = |index: usize| {
                        let register = inst.operands[index].virtual_register;
                        scratch
                            .vreg_class_at(register.0 as usize)
                            .map(|class| graph.find_const(class))
                    };
                    let result = class_of(2)?;
                    let slot = &mut classes[result.0 as usize];
                    if slot.original_right_class == NO_REGION_POS {
                        slot.original_right_class = class_of(1)?.0;
                    }
                }
                for operand in &inst.operands {
                    if operand.access == RegisterOperandAccess::Def {
                        continue;
                    }
                    let operand_index = operand.virtual_register.0 as usize;
                    if operand_index < virtual_register_capacity
                        && !scratch.vregs[operand_index].defined_in_region
                    {
                        if scratch.vregs[operand_index].original_last_external_use == NO_REGION_POS
                        {
                            scratch
                                .used_external_registers
                                .push(operand.virtual_register);
                        }
                        scratch.vregs[operand_index].original_last_external_use =
                            original_position as u32;
                    }
                }
            }
            #[cfg(feature = "dag-bytes")]
            if let Some(capture) = capture.as_deref_mut() {
                capture.record(&graph, model, &dp, schedule, emit_rows, scratch);
            }
            for (schedule_index, &class) in schedule.iter().enumerate() {
                let root = graph.find_const(class);
                classes[root.0 as usize].schedule_position = schedule_index as u32;
                let cost = dp.class_cost(&graph, root)?;
                let node = graph.node(cost.best_node);
                let (children, child_count) = node.children();
                for &child in &children[..child_count] {
                    let child_root = graph.find_const(child);
                    if let Some(child_cost) = dp.class_cost(&graph, child_root)
                        && let ENode::External(register)
                        | ENode::ExternalVec(register)
                        | ENode::ExternalBank(register, _) = graph.node(child_cost.best_node)
                        && (register.0 as usize) < virtual_register_capacity
                    {
                        scratch.vregs[register.0 as usize].new_last_external_use =
                            schedule_index as u32;
                    }
                }
            }
            for &(destination_register, _) in &scratch.live_out_vregs {
                let root_class =
                    graph.find_const(scratch.vreg_class_at(destination_register.0 as usize)?);
                let cost = dp.class_cost(&graph, root_class)?;
                if let ENode::External(register)
                | ENode::ExternalVec(register)
                | ENode::ExternalBank(register, _) = graph.node(cost.best_node)
                    && (register.0 as usize) < virtual_register_capacity
                {
                    scratch.vregs[register.0 as usize].new_last_external_use =
                        schedule.len() as u32;
                }
            }

            // Account for any CopyI64 / PackedCopy128Reg needed when a live-out root
            // simplifies to an External vreg or shares an e-class with an earlier live-out root.
            let mut external_copies = Vec::new();
            let mut internal_outputs = Vec::new();
            for &(destination_register, original_position) in &scratch.live_out_vregs {
                let root_class =
                    graph.find_const(scratch.vreg_class_at(destination_register.0 as usize)?);
                let cost = dp.class_cost(&graph, root_class)?;
                if let ENode::External(source)
                | ENode::ExternalVec(source)
                | ENode::ExternalBank(source, _) = graph.node(cost.best_node)
                {
                    if source != destination_register {
                        external_copies.push((source, destination_register, original_position));
                    }
                } else if classes[root_class.0 as usize].primary_root.is_none()
                    && classes[root_class.0 as usize].schedule_position != NO_REGION_POS
                    && {
                        let schedule_index =
                            classes[root_class.0 as usize].schedule_position as usize;
                        !scratch.used_external_registers.iter().any(|&register| {
                            let register_index = register.0 as usize;
                            scratch
                                .orig_last_ext_use_at(register_index)
                                .is_some_and(|last_use| last_use <= original_position)
                                && scratch
                                    .new_last_ext_use_at(register_index)
                                    .is_some_and(|last_use| last_use > schedule_index)
                        })
                    }
                {
                    classes[root_class.0 as usize].primary_root =
                        Some((destination_register, original_position));
                } else {
                    internal_outputs.push((root_class, destination_register, original_position));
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
                    .any(|&(class, _, _)| classes[class.0 as usize].primary_root.is_none())
            {
                placement::schedule_with_policy(
                    model.search,
                    &graph,
                    &dp,
                    schedule,
                    &scratch.live_out_vregs,
                    &scratch.root_classes,
                    model.arch,
                    |node| {
                        if !emit_rows.can_emit_form(&graph.forms, node, &scratch.region_live_units)
                        {
                            return None;
                        }
                        prices.borrow_mut().node_bytes(&graph, emit_rows, node)
                    },
                    |class, source| {
                        let last_use = scratch.orig_last_ext_use_at(source.0 as usize)?;
                        // The class also carries singleton ranges and folded facts
                        // proved during saturation, beyond literal producers.
                        let literal = graph.const_val(class).filter(|&value| {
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
                                && emit_rows.can_emit_form(
                                    &graph.forms,
                                    node,
                                    &scratch.region_live_units,
                                )
                                && prices.borrow_mut().node_bytes(&graph, emit_rows, node)
                                    == Some(bytes)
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
                let best = graph.node(dp.class_cost(&graph, class)?.best_node);
                let emitted_node = direct
                    .as_ref()
                    .and_then(|plan| plan.replacement(&graph, class))
                    .unwrap_or(best);
                if matches!(
                    emitted_node,
                    ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
                ) {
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
                for slot in classes.iter_mut() {
                    slot.primary_root = None;
                }
                for (&class, &(destination, position)) in
                    scratch.root_classes.iter().zip(&scratch.live_out_vregs)
                {
                    let primary = &mut classes[class.0 as usize].primary_root;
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
            if !checked_arithmetic.is_empty() {
                for &(_, original_position, ..) in &checked_arithmetic {
                    for operand_register in region[original_position].vreg_uses() {
                        let raw_class =
                            scratch.vregs[operand_register.0 as usize].register_to_class;
                        if raw_class == NO_REGION_POS {
                            continue;
                        }
                        let operand_class = graph.find_const(EClassId(raw_class));
                        if classes[operand_class.0 as usize].primary_root.is_some()
                            || classes[operand_class.0 as usize].checked_operand.is_some()
                        {
                            continue;
                        }
                        if let Some(def_position) =
                            region[..original_position].iter().rposition(|inst| {
                                inst.operands.last().is_some_and(|operand| {
                                    operand.access.writes()
                                        && operand.virtual_register == operand_register
                                })
                            })
                        {
                            classes[operand_class.0 as usize].checked_operand =
                                Some((operand_register, def_position));
                        }
                    }
                }
            }
            // Count every copy emitted directly in the schedule loop below,
            // including deferred saves, primary outputs, and checked-arithmetic
            // operand restorations.
            let mut direct_copies = 0usize;
            for &class in direct
                .as_ref()
                .map_or(schedule, |plan| plan.order.as_slice())
            {
                let root = graph.find_const(class);
                let best = graph.node(dp.class_cost(&graph, root)?.best_node);
                let node = direct
                    .as_ref()
                    .and_then(|plan| plan.replacement(&graph, root))
                    .unwrap_or(best);
                if let ENode::External(source)
                | ENode::ExternalVec(source)
                | ENode::ExternalBank(source, _) = node
                {
                    let register = direct
                        .as_ref()
                        .and_then(|plan| plan.inputs[root.0 as usize])
                        .unwrap_or(source);
                    if direct
                        .as_ref()
                        .is_some_and(|plan| plan.deferred[root.0 as usize])
                        || classes[root.0 as usize]
                            .primary_root
                            .or(classes[root.0 as usize].checked_operand)
                            .is_some_and(|(destination, _)| destination != register)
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
            let mut build_copy = |bank, source, destination, id, provenance| {
                if bank == RegFileClass::Gpr {
                    copy_cycles = copy_cycles.saturating_add(1);
                    return Some(emit_rows.build_copy(source, destination, id, provenance));
                }
                copy_cycles = copy_cycles.saturating_add(model.table.simd.copy.latency);
                emit_rows.build_vector_copy(bank, source, destination, id, provenance)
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
            // Reuses `dp_emitted_slot` now that DP extraction has finished.
            dp_emitted_slot.clear();
            dp_emitted_slot.resize(region.len(), false);
            let preserved_original_position = &mut dp_emitted_slot;

            // Emit instructions in Sethi-Ullman schedule order!
            // The same selected home serves early users and the first output
            // copy. Once materialized, later users read that destination.
            let mut class_vreg = direct.as_mut().map_or_else(
                || {
                    scratch.class_register_buffer.clear();
                    scratch.class_register_buffer.resize(class_count, None);
                    std::mem::take(&mut scratch.class_register_buffer)
                },
                |placement| std::mem::take(&mut placement.inputs),
            );

            let mut emitted: Vec<SelectedInstruction> = Vec::with_capacity(total_new_insts);

            for &class in direct
                .as_ref()
                .map_or(schedule, |placement| placement.order.as_slice())
            {
                let root = graph.find_const(class);
                let cost = dp.class_cost(&graph, root)?;
                // Emit the same alternatives whose dependencies and write
                // hazards determined the order.
                let node = direct
                    .as_ref()
                    .and_then(|placement| placement.replacement(&graph, root))
                    .unwrap_or_else(|| graph.node(cost.best_node));
                if let ENode::External(source)
                | ENode::ExternalVec(source)
                | ENode::ExternalBank(source, _) = node
                {
                    let register = class_vreg[root.0 as usize].unwrap_or(source);
                    class_vreg[root.0 as usize] = Some(register);
                    if direct
                        .as_ref()
                        .is_some_and(|placement| placement.deferred[root.0 as usize])
                    {
                        let id = alloc_inst_id(&mut proposed_instruction);
                        let source_bank = bank(register);
                        let temporary = alloc_scratch_vreg(
                            &mut proposed_register,
                            register_class(source_bank)?,
                            source_bank,
                            id,
                            &mut proposed_registers,
                        );
                        let provenance = SelectedInstructionProvenance::default();
                        emitted.push(build_copy(
                            source_bank,
                            register,
                            temporary,
                            id,
                            provenance,
                        )?);
                        class_vreg[root.0 as usize] = Some(temporary);
                    } else if let Some((destination, position)) = classes[root.0 as usize]
                        .primary_root
                        .or(classes[root.0 as usize].checked_operand)
                        && destination != register
                    {
                        let original = &region[position];
                        let provenance = original.provenance.clone();
                        emitted.push(build_copy(
                            bank(destination),
                            register,
                            destination,
                            original.id,
                            provenance,
                        )?);
                        preserved_original_position[position] = true;
                        class_vreg[root.0 as usize] = Some(destination);
                    }
                    continue;
                }

                let (destination_register, inst_id, provenance, original_position_option) =
                    if let Some((root_vreg, original_position)) =
                        classes[root.0 as usize].primary_root
                    {
                        let original = &region[original_position];
                        (
                            root_vreg,
                            original.id,
                            original.provenance.clone(),
                            Some(original_position),
                        )
                    } else if let Some((operand_vreg, original_position)) =
                        classes[root.0 as usize].checked_operand
                    {
                        let original = &region[original_position];
                        (
                            operand_vreg,
                            original.id,
                            original.provenance.clone(),
                            Some(original_position),
                        )
                    } else {
                        let id = alloc_inst_id(&mut proposed_instruction);
                        let register = alloc_scratch_vreg(
                            &mut proposed_register,
                            register_class(node.reg_class())?,
                            node.reg_class(),
                            id,
                            &mut proposed_registers,
                        );
                        (register, id, SelectedInstructionProvenance::default(), None)
                    };

                let mut preferred = None;
                if !checked_arithmetic.is_empty() {
                    let start =
                        checked_arithmetic.partition_point(|(result, ..)| result.0 < root.0);
                    let primary_position = classes[root.0 as usize]
                        .primary_root
                        .map(|(_, position)| position);
                    // Reserve each deferred output's proof for its own emission.
                    // A scratch computation must never spend that occurrence twice.
                    for &(result, position, checked, obligation, accepted_fact) in
                        &checked_arithmetic[start..]
                    {
                        if result != root {
                            break;
                        }
                        let destination =
                            region[position].operands.last()?.virtual_register.0 as usize;
                        if primary_position != Some(position)
                            && (preferred.is_some()
                                || total_uses[destination]
                                    > scratch.vregs[destination].internal_uses)
                        {
                            continue;
                        }
                        if let Some(kind) = checked_arithmetic_kind(
                            &graph,
                            checked,
                            node,
                            obligation,
                            accepted_fact,
                        ) {
                            preferred = Some((position, kind));
                            if primary_position == Some(position) {
                                break;
                            }
                        }
                    }
                }
                let mut node = node;
                if let ENode::PureOp(operation, children) = &mut node
                    && operation.commutative
                    && classes[root.0 as usize].original_right_class
                        == graph.find_const(children[0]).0
                {
                    children.swap(0, 1);
                }
                let mut matched_checked_uses: u8 = 0;
                let mut inst = emit_rows.build_form(
                    &graph.forms,
                    node,
                    destination_register,
                    inst_id,
                    provenance,
                    |child| {
                        let child_root = graph.find_const(child);
                        if let Some((orig_pos, _)) = preferred {
                            for (use_index, orig_reg) in region[orig_pos].vreg_uses().enumerate() {
                                if use_index < 8 && (matched_checked_uses & (1u8 << use_index)) != 0
                                {
                                    continue;
                                }
                                let reg_index = orig_reg.0 as usize;
                                if reg_index < virtual_register_capacity {
                                    let raw_class = scratch.vregs[reg_index].register_to_class;
                                    if raw_class != NO_REGION_POS
                                        && graph.find_const(EClassId(raw_class)) == child_root
                                        && (!scratch.vregs[reg_index].defined_in_region
                                            || class_vreg[child_root.0 as usize] == Some(orig_reg)
                                            || emitted.iter().any(|prior| {
                                                prior.vreg_defs().any(|defined| defined == orig_reg)
                                            }))
                                    {
                                        if use_index < 8 {
                                            matched_checked_uses |= 1u8 << use_index;
                                        }
                                        return Some(orig_reg);
                                    }
                                }
                            }
                        }
                        class_vreg[child_root.0 as usize]
                    },
                )?;
                if matches!(inst.kind, SelectedInstructionKind::ImageAddress { .. }) {
                    // The winning address may define a scratch or a different
                    // live-out. Keep its fixup provenance on the selected row.
                    let position = original_position_option
                        .filter(|&position| region[position].kind == inst.kind)
                        .unwrap_or(classes[root.0 as usize].image_origin as usize);
                    let original = region.get(position)?;
                    if original.kind != inst.kind {
                        return None;
                    }
                    inst.provenance = original.provenance.clone();
                    preserved_original_position[position] = true;
                } else if let Some(original_position) = original_position_option {
                    preserved_original_position[original_position] = true;
                }
                if let Some((position, kind)) = preferred {
                    inst.kind = kind;
                    let source_provenance = &region[position].provenance;
                    if !preserved_original_position[position] {
                        merge_provenance_into(&mut inst.provenance, source_provenance);
                        preserved_original_position[position] = true;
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
                class_vreg[root.0 as usize] = Some(destination_register);
                emitted.push(inst);
            }

            // Emit a width-matched copy for any live-out root that simplified to an external vreg
            // or shares its canonical e-class with another live-out root.
            // Emit copies reading external vregs first (using a scratch if an external
            // vreg is copied to multiple live-out roots or an earlier live-out copy
            // would overlap a later external source) so no live-out root overlaps an
            // external register that died earlier in the original region.
            let mut deferred_ext_copies: Vec<(VirtualRegisterId, VirtualRegisterId, usize)> =
                Vec::new();
            for (source_register, destination_register, original_position) in external_copies {
                let slot = preserved
                    .iter_mut()
                    .find(|(source, _)| *source == source_register);
                let mut actual_source = slot.as_ref().and_then(|entry| entry.1);
                if let Some((_, register)) = slot
                    && actual_source.is_none()
                {
                    let id = alloc_inst_id(&mut proposed_instruction);
                    let destination_bank = bank(destination_register);
                    let scratch = alloc_scratch_vreg(
                        &mut proposed_register,
                        register_class(destination_bank)?,
                        destination_bank,
                        id,
                        &mut proposed_registers,
                    );
                    emitted.push(build_copy(
                        bank(destination_register),
                        source_register,
                        scratch,
                        id,
                        SelectedInstructionProvenance::default(),
                    )?);
                    *register = Some(scratch);
                    actual_source = Some(scratch);
                }
                if let Some(scratch) = actual_source
                    && needs_ext_scratch
                {
                    deferred_ext_copies.push((scratch, destination_register, original_position));
                    continue;
                }
                let resolved_source = actual_source.unwrap_or(source_register);
                let original = &region[original_position];
                let provenance = original.provenance.clone();
                emitted.push(build_copy(
                    bank(destination_register),
                    resolved_source,
                    destination_register,
                    original.id,
                    provenance,
                )?);
                preserved_original_position[original_position] = true;
            }
            for (class, destination, position) in internal_outputs {
                let mut emitted_exact = false;
                if !checked_arithmetic.is_empty()
                    && let Some(class_cost) = dp.class_cost(&graph, class)
                {
                    let selected_node = graph.node(class_cost.best_node);
                    let start =
                        checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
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
                            &graph,
                            checked,
                            selected_node,
                            obligation,
                            accepted_fact,
                        ) {
                            let original = &region[position];
                            let provenance = original.provenance.clone();
                            let mut matched_checked_uses: u8 = 0;
                            if let Some(mut exact_inst) = emit_rows.build_form(
                                &graph.forms,
                                selected_node,
                                destination,
                                original.id,
                                provenance,
                                |child| {
                                    let child_root = graph.find_const(child);
                                    for (use_index, orig_reg) in original.vreg_uses().enumerate() {
                                        if use_index < 8
                                            && (matched_checked_uses & (1u8 << use_index)) != 0
                                        {
                                            continue;
                                        }
                                        let reg_index = orig_reg.0 as usize;
                                        if reg_index < virtual_register_capacity {
                                            let raw_class =
                                                scratch.vregs[reg_index].register_to_class;
                                            if raw_class != NO_REGION_POS
                                                && graph.find_const(EClassId(raw_class))
                                                    == child_root
                                                && (!scratch.vregs[reg_index].defined_in_region
                                                    || class_vreg[child_root.0 as usize]
                                                        == Some(orig_reg)
                                                    || emitted.iter().any(|prior| {
                                                        prior
                                                            .vreg_defs()
                                                            .any(|defined| defined == orig_reg)
                                                    }))
                                            {
                                                if use_index < 8 {
                                                    matched_checked_uses |= 1u8 << use_index;
                                                }
                                                return Some(orig_reg);
                                            }
                                        }
                                    }
                                    class_vreg[child_root.0 as usize]
                                },
                            ) {
                                exact_inst.kind = kind;
                                #[cfg(feature = "dag-bytes")]
                                if let Some(capture) = capture.as_deref_mut() {
                                    capture.transport(position);
                                }
                                // Keep the existing scalar rematerialization charge.
                                new_cycles = new_cycles.saturating_add(1);
                                emitted.push(exact_inst);
                                preserved_original_position[position] = true;
                                emitted_exact = true;
                                break;
                            }
                        }
                    }
                }
                if !emitted_exact {
                    deferred_ext_copies.push((
                        class_vreg[class.0 as usize]?,
                        destination,
                        position,
                    ));
                }
            }
            for (source_register, destination_register, original_position) in deferred_ext_copies {
                let original = &region[original_position];
                let provenance = original.provenance.clone();
                emitted.push(build_copy(
                    bank(destination_register),
                    source_register,
                    destination_register,
                    original.id,
                    provenance,
                )?);
                preserved_original_position[original_position] = true;
            }
            for (position, inst) in region.iter().enumerate() {
                if preserved_original_position[position] || inst.provenance.is_empty() {
                    continue;
                }
                // Image fixups can use the trailing operation as their key.
                let host = emitted.iter_mut().find(|row| {
                    !matches!(row.kind, SelectedInstructionKind::ImageAddress { .. })
                })?;
                merge_provenance_into(&mut host.provenance, &inst.provenance);
            }

            let new_cycles = new_cycles.saturating_add(copy_cycles);
            debug_assert_eq!(emitted.len(), total_new_insts);
            // Use real placements on both sides. The schedule before placement
            // cannot account for all copies or their additional live ranges.
            let mut reduced_vector_peak = false;
            let bottleneck = if vector_region {
                let needed = virtual_register_capacity.max(proposed_register as usize);
                if scratch.peak_remaining_uses.len() < needed {
                    scratch.peak_remaining_uses.resize(needed, 0);
                }
                let (original, proposed) = scratch.simd_costs.split_at(original_cost_count);
                let mut score = |instructions: &[SelectedInstruction],
                                 costs: &[dp_extract::OpCost]| {
                    dp_extract::placed_score(
                        model,
                        instructions,
                        costs,
                        &scratch.live_out_vregs,
                        &mut scratch.peak_remaining_uses,
                    )
                };
                let (new_score, new_peak) = score(&emitted, proposed)?;
                let (old_score, old_peak) = score(region, original)?;
                reduced_vector_peak = new_peak < old_peak;
                new_score.cmp(&old_score)
            } else if model.prices_hot_scalar()
                && scratch
                    .touched_vregs
                    .iter()
                    .all(|&register| bank(VirtualRegisterId(register)) == RegFileClass::Gpr)
            {
                let needed = virtual_register_capacity.max(proposed_register as usize);
                if scratch.peak_remaining_uses.len() < needed {
                    scratch.peak_remaining_uses.resize(needed, 0);
                }
                let mut score = |instructions: &[SelectedInstruction]| {
                    dp_extract::placed_scalar_score(
                        model,
                        instructions,
                        &scratch.live_out_vregs,
                        &mut scratch.peak_remaining_uses,
                    )
                };
                let (new_score, _) = score(&emitted)?;
                let (old_score, _) = score(region)?;
                new_score.cmp(&old_score)
            } else if model.arch == Architecture::X86_64
                && scratch.touched_vregs.len() + proposed_registers.len()
                    > usize::from(model.target_reg_budget)
                && scratch
                    .touched_vregs
                    .iter()
                    .all(|&register| bank(VirtualRegisterId(register)) == RegFileClass::Gpr)
            {
                let needed = virtual_register_capacity.max(proposed_register as usize);
                if scratch.peak_remaining_uses.len() < needed {
                    scratch.peak_remaining_uses.resize(needed, 0);
                }
                let mut pressure = |instructions: &[SelectedInstruction]| {
                    dp_extract::placed_gpr_pressure(
                        model,
                        instructions,
                        &scratch.live_out_vregs,
                        &mut scratch.peak_remaining_uses,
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
                if model.wide_region {
                    // Include live inputs and actual copies. An apparent reduction
                    // in internal temporaries alone can disrupt folded reloads.
                    return reduced_vector_peak;
                }
                if !preserved.is_empty() || direct.is_some() || direct_copies > 0 {
                    return false;
                }
                // The graph peak does not account for scratch or direct-copy lifetimes.
                let old_peak = region_peak_live_regs(
                    region,
                    virtual_register_capacity,
                    &mut scratch.vregs,
                    &scratch.live_out_vregs,
                    &mut scratch.peak_remaining_uses,
                );
                schedule_peak_live_regs(&graph, &dp, schedule, &scratch.root_classes) < old_peak
            };
            let lowered_bool_select = region.len() == 1
                && emitted.len() == 1
                && matches!(region[0].kind, SelectedInstructionKind::SelectI64 { .. })
                && selected_instructions::SelectI64Condition::from_materialize_boolean(
                    emitted[0].kind,
                )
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
            if !improved {
                return None;
            }
            copy_validation::check(region, &emitted, total_uses, known_consts, emit_rows)?;
            *next_inst_id = proposed_instruction;
            *next_vreg_id = proposed_register;
            new_scratch_vregs.extend(proposed_registers);
            Some((emitted, i64::from(baseline_cycles) - i64::from(new_cycles)))
        })();
        scratch.egraph = graph;
        scratch.saturate_scratch = saturate_scratch_slot;
        scratch.dp_scratch = dp_scratch_slot;
        scratch.dp_schedule = dp_schedule_slot;
        scratch.dp_emitted = dp_emitted_slot;
        scratch.classes = classes_slot;
        result
    }
}

/// Measures peak live registers inside the original instruction sequence of a pure region.
fn region_peak_live_regs(
    region: &[SelectedInstruction],
    virtual_register_capacity: usize,
    virtual_registers: &mut [RegionVregSlot],
    live_out_vregs: &[(VirtualRegisterId, usize)],
    remaining_uses: &mut [u32],
) -> usize {
    for instruction in region {
        for operand in &instruction.operands[..instruction.operands.len() - 1] {
            let register_index = operand.virtual_register.0 as usize;
            if register_index < virtual_register_capacity
                && virtual_registers[register_index].defined_in_region
            {
                remaining_uses[register_index] += 1;
            }
        }
    }
    for &(register, _) in live_out_vregs {
        remaining_uses[register.0 as usize] += 1;
    }
    let mut current_live = 0usize;
    let mut peak = 0usize;
    for instruction in region {
        for operand in &instruction.operands[..instruction.operands.len() - 1] {
            let register_index = operand.virtual_register.0 as usize;
            if register_index < virtual_register_capacity
                && virtual_registers[register_index].peak_live
                && remaining_uses[register_index] > 0
            {
                remaining_uses[register_index] -= 1;
                if remaining_uses[register_index] == 0 {
                    virtual_registers[register_index].peak_live = false;
                    current_live -= 1;
                }
            }
        }
        let destination = instruction.operands[instruction.operands.len() - 1]
            .virtual_register
            .0 as usize;
        if remaining_uses[destination] > 0 && !virtual_registers[destination].peak_live {
            virtual_registers[destination].peak_live = true;
            current_live += 1;
            peak = peak.max(current_live);
        }
    }
    peak
}

/// Measures peak live registers for non-External nodes in the extracted schedule.
fn schedule_peak_live_regs(
    graph: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let class_count = graph.class_count();
    let mut is_computed = vec![false; class_count];
    for &class in schedule {
        if let Some(cost) = dp.class_cost(graph, class)
            && !matches!(
                graph.node(cost.best_node),
                ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
            )
        {
            is_computed[graph.find_const(class).0 as usize] = true;
        }
    }
    let mut remaining_uses = vec![0usize; class_count];
    for &class in schedule {
        if let Some(cost) = dp.class_cost(graph, class) {
            let (children, arity) = graph.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &child in &children[..arity] {
                let canonical_child = graph.find_const(child);
                if is_computed[canonical_child.0 as usize]
                    && !seen[..seen_len].contains(&canonical_child)
                {
                    seen[seen_len] = canonical_child;
                    seen_len += 1;
                    remaining_uses[canonical_child.0 as usize] += 1;
                }
            }
        }
    }
    for &root in roots {
        let root_class = graph.find_const(root);
        if is_computed[root_class.0 as usize] {
            remaining_uses[root_class.0 as usize] += 1;
        }
    }
    let mut live = vec![false; class_count];
    let mut current_live = 0usize;
    let mut peak = 0usize;
    for &class in schedule {
        let root_class = graph.find_const(class);
        if !is_computed[root_class.0 as usize] {
            continue;
        }
        if let Some(cost) = dp.class_cost(graph, root_class) {
            let (children, arity) = graph.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &child in &children[..arity] {
                let canonical_child = graph.find_const(child);
                if live[canonical_child.0 as usize] && !seen[..seen_len].contains(&canonical_child)
                {
                    seen[seen_len] = canonical_child;
                    seen_len += 1;
                    if remaining_uses[canonical_child.0 as usize] > 0 {
                        remaining_uses[canonical_child.0 as usize] -= 1;
                        if remaining_uses[canonical_child.0 as usize] == 0 {
                            live[canonical_child.0 as usize] = false;
                            current_live -= 1;
                        }
                    }
                }
            }
        }
        if remaining_uses[root_class.0 as usize] > 0 && !live[root_class.0 as usize] {
            live[root_class.0 as usize] = true;
            current_live += 1;
            peak = peak.max(current_live);
        }
    }
    peak
}
