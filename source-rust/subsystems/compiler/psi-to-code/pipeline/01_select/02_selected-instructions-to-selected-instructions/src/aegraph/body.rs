// Orchestrate whole-function `aegraph` optimization: compute per-vreg def/use/barrier tables, partition blocks into maximal pure regions, run optional single-producer lookback folds, and resync virtual-register origin anchors after rewrites.

use super::admission::is_pure_aegraph_inst;
#[cfg(not(feature = "dag-bytes"))]
use super::admission::is_syntactically_pure_aegraph_inst;
use super::dp_extract::TargetCostModel;
use super::egraph::RegFileClass;
use super::egraph::{self, VectorLaneWidth};
use super::emit_rows::{EmitRows, integer_value_to_u64};
use super::entry_ranges::EntryRanges;
use super::liveness::{FunctionImplicitLiveness, LiveImplicitUnits};
use super::pure::wide_vector;
use super::region::{RegionContext, RegionScratch};
use super::visibility;
use super::vreg_ranges::{known_flag_outcome_from_compare, propagate_function_vreg_ranges};
use selected_instruction_analyses::AvailableFeatures;

#[cfg(feature = "dag-bytes")]
use super::{byte_capture, byte_sites};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    LocalStorageSlotId, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccessRole, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use target::Architecture;

fn available(
    machine: &selected_instruction_analyses::FunctionMachineContext,
    block: selected_instructions::SelectedBlockId,
) -> AvailableFeatures {
    let availability = machine.availability();
    if machine.target().architecture == Architecture::Aarch64
        && matches!(
            availability.policies(),
            target::TargetCpuFeaturePolicies::None
        )
    {
        // Contract-free normalization has no runtime feature proofs.
        return AvailableFeatures::Aarch64(target::Aarch64FeatureSet::BASELINE_AARCH64);
    }
    availability
        .block_entry(block)
        .unwrap_or(AvailableFeatures::None)
}

fn spill_register_of_memory_access(role: SelectedMemoryAccessRole) -> Option<VirtualRegisterId> {
    match role {
        SelectedMemoryAccessRole::ReadLocal {
            slot: LocalStorageSlotId::Spill { register },
        }
        | SelectedMemoryAccessRole::WriteLocal {
            slot: LocalStorageSlotId::Spill { register },
        }
        | SelectedMemoryAccessRole::AddressLocal {
            slot: LocalStorageSlotId::Spill { register },
        } => Some(register),
        SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => None,
    }
}

const AEGRAPH_SCRATCH_BUFFER_BUDGET_BYTES: usize = 64 * 1024;

fn trim_vec_to_l2<T>(buffer: &mut Vec<T>) {
    let elem_size = std::mem::size_of::<T>().max(1);
    let max_elems = AEGRAPH_SCRATCH_BUFFER_BUDGET_BYTES / elem_size;
    if buffer.capacity() > max_elems {
        buffer.clear();
        buffer.shrink_to(max_elems);
    }
}

#[derive(Default)]
pub(crate) struct AeGraphBodyScratch {
    #[cfg(all(test, not(feature = "dag-bytes")))]
    pub(super) force_regions: bool,
    #[cfg(not(feature = "dag-bytes"))]
    eligible_blocks: selected_instructions::scratch::StampSet,
    region_scratch: Option<RegionScratch>,
    live_implicit: LiveImplicitUnits,
    def_count: Vec<u32>,
    banks: Vec<Option<RegFileClass>>,
    is_vec128: Vec<bool>,
    known_consts: Vec<Option<u64>>,
    entry_ranges: Vec<Option<operation_evidence::value_ranges::ValueRange>>,
    total_uses: Vec<u32>,
    is_edge_transfer_arg: Vec<bool>,
    initial_def_inst: Vec<Option<SelectedInstructionId>>,
    entry_range_lanes: Vec<VectorLaneWidth>,
    protected_foreign_ops: Vec<semantic_vocabulary::OperationId>,
    mem_inst_ids: Vec<SelectedInstructionId>,
    new_scratch_vregs: Vec<VirtualRegister>,
    saved_ranges: Vec<(
        usize,
        Option<operation_evidence::value_ranges::ValueRange>,
        VectorLaneWidth,
    )>,
    defining_inst: Vec<Option<(SelectedInstructionId, Option<u16>)>>,
    surviving_insts: Vec<bool>,
}

impl AeGraphBodyScratch {
    fn trim_to_l2_budget(&mut self) {
        trim_vec_to_l2(&mut self.def_count);
        trim_vec_to_l2(&mut self.banks);
        trim_vec_to_l2(&mut self.is_vec128);
        trim_vec_to_l2(&mut self.known_consts);
        trim_vec_to_l2(&mut self.entry_ranges);
        trim_vec_to_l2(&mut self.total_uses);
        trim_vec_to_l2(&mut self.is_edge_transfer_arg);
        trim_vec_to_l2(&mut self.initial_def_inst);
        trim_vec_to_l2(&mut self.entry_range_lanes);
        trim_vec_to_l2(&mut self.protected_foreign_ops);
        trim_vec_to_l2(&mut self.mem_inst_ids);
        trim_vec_to_l2(&mut self.new_scratch_vregs);
        trim_vec_to_l2(&mut self.saved_ranges);
        trim_vec_to_l2(&mut self.defining_inst);
        trim_vec_to_l2(&mut self.surviving_insts);
    }
}

#[derive(Clone, Copy)]
pub(crate) struct AeGraphTarget<'a> {
    pub(crate) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(crate) keys: &'a SelectedConstraintKeys,
    pub(crate) gpr64_class: RegisterClassId,
    pub(crate) proved_value_ranges: Option<EntryRanges<'a>>,
    pub(crate) model: &'a TargetCostModel,
    pub(crate) machine: &'a selected_instruction_analyses::FunctionMachineContext,
    pub(crate) known_has_candidate: bool,
    pub(crate) emit_rows: Option<&'a EmitRows<'a>>,
}

#[cfg(not(feature = "dag-bytes"))]
fn is_lookback_tail_producer_kind(instruction: &SelectedInstruction) -> bool {
    use SelectedInstructionKind::*;
    !instruction.provenance.has_any_obligations()
        && instruction.implicit_defs.is_empty()
        && matches!(
            instruction.kind,
            CopyI64
                | MaterializeI64 { .. }
                | ShiftLeftI64Immediate { .. }
                | ShiftRightU64Immediate { .. }
                | ShiftRightI64Immediate { .. }
                | BitwiseAndI64Mask { .. }
                | ZeroExtendU8
                | ZeroExtendU16
                | ZeroExtendU32
                | WrappingMultiplyI64
                | WrappingAddI64
                | WrappingSubtractI64
        )
}

#[cfg(not(feature = "dag-bytes"))]
fn is_lookback_separator_inst(instruction: &SelectedInstruction) -> bool {
    use SelectedInstructionKind::*;
    matches!(
        instruction.kind,
        Load8 { .. }
            | Load16 { .. }
            | Load32 { .. }
            | Load64 { .. }
            | Load8Frame { .. }
            | Load16Frame { .. }
            | Load32Frame { .. }
            | Load64Frame { .. }
            | LoadIndexed { .. }
            | AddressOffset { .. }
            | FrameAddress { .. }
            | BitwiseAndI64Immediate { .. }
            | BitwiseOrI64Immediate { .. }
            | BitwiseXorI64Immediate { .. }
    ) && instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.provenance.edges_slice().is_empty()
}

/// Prove independence before building range and use tables. Only plain
/// scalar entry operands can bypass propagation. A repeated input (including
/// commuted CSE), a producer dependency, or a mask collision keeps the run.
/// Distinct literals are compared by bits, irrespective of signed spelling.
#[cfg(not(feature = "dag-bytes"))]
#[derive(Default)]
struct IndependentRoots {
    inputs: u64,
    literals: u64,
}

#[cfg(not(feature = "dag-bytes"))]
impl IndependentRoots {
    fn record(
        &mut self,
        function: &SelectedFunction,
        inst: &SelectedInstruction,
        architecture: Architecture,
        has_ranges: bool,
    ) -> bool {
        use SelectedInstructionKind as Kind;
        if let Kind::MaterializeI64 { value } = inst.kind {
            let Some(bits) = integer_value_to_u64(value.into_integer_value()) else {
                return false;
            };
            if inst.operands.len() != 1 || (architecture == Architecture::X86_64 && bits == 0) {
                return false;
            }
            let bit = 1u64 << (bits.wrapping_mul(0x9e3779b97f4a7c15) >> 58);
            let distinct = self.literals & bit == 0;
            self.literals |= bit;
            return distinct;
        }
        if has_ranges
            || !matches!(
                inst.kind,
                Kind::BitwiseNotI64
                    | Kind::WrappingAddI64
                    | Kind::WrappingSubtractI64
                    | Kind::BitwiseAndI64
                    | Kind::BitwiseOrI64
                    | Kind::BitwiseXorI64
            )
        {
            return false;
        }
        for input in inst.vreg_uses() {
            let bit = 1u64 << (input.0 % 64);
            if self.inputs & bit != 0 || !function.virtual_register(input).is_some_and(|register|
                matches!(register.origin, VirtualRegisterOrigin::EntryParameter { .. })
                && matches!(register.scalar_type, semantic_vocabulary::ScalarType::Integer(integer) if integer.bits() == Some(64))) {
                return false;
            }
            self.inputs |= bit;
        }
        true
    }
}

/// Dead roots are actionable even without algebraic simplification. Require
/// a witnessed later use for every independent result before skipping it.
#[cfg(not(feature = "dag-bytes"))]
fn collect_actionable_blocks(
    eligible: &mut selected_instructions::scratch::StampSet,
    function: &SelectedFunction,
    architecture: Architecture,
    machine: &selected_instruction_analyses::FunctionMachineContext,
    model: &TargetCostModel,
    emit_rows: &EmitRows<'_>,
    has_ranges: bool,
) -> bool {
    use super::dp_extract::bitwise;

    let has_settlements = !function.boundary_settlements.is_empty();
    let check_lookback = model.search.lookback;

    eligible.clear();
    let mut any = false;
    for (index, block) in function.blocks.iter().enumerate() {
        if has_settlements
            && function
                .boundary_settlements
                .iter()
                .any(|settlement| settlement.block == block.id)
        {
            continue;
        }
        if block.instructions.is_empty() {
            continue;
        }
        let actionable = || {
            let available_features = available(machine, block.id);
            if architecture == Architecture::X86_64 {
                let features = available_features.x86_features();
                if bitwise::has_any_eligible_feature(features)
                    && block
                        .instructions
                        .iter()
                        .skip(1)
                        .any(|row| bitwise::eligible_root(row.kind, features))
                {
                    return true;
                }
            }

            let mut roots = IndependentRoots::default();
            let mut prev_lookback_def: Option<VirtualRegisterId> = None;
            for (inst_index, inst) in block.instructions.iter().enumerate() {
                if is_syntactically_pure_aegraph_inst(inst, available_features, emit_rows) {
                    if !roots.record(function, inst, architecture, has_ranges) {
                        return true;
                    }
                    if check_lookback
                        && let Some(producer_vreg) = prev_lookback_def
                        && inst.vreg_uses().any(|input| input == producer_vreg)
                    {
                        return true;
                    }
                    let Some(destination) = inst.operands.last() else {
                        return true;
                    };
                    let dest = destination.virtual_register;
                    let used_in_body =
                        block.instructions[inst_index + 1..]
                            .iter()
                            .take(16)
                            .any(|later| {
                                later
                                    .operands
                                    .iter()
                                    .any(|op| op.access.reads() && op.virtual_register == dest)
                            });
                    let used_in_term = !used_in_body
                        && (terminator_instruction(&block.terminator)
                            .operands
                            .iter()
                            .any(|op| op.access.reads() && op.virtual_register == dest)
                            || terminator_successors(&block.terminator)
                                .into_iter()
                                .any(|succ| {
                                    let mut found = false;
                                    successor_registers(succ, |role, reg| {
                                        if reg == dest
                                            && matches!(
                                                role,
                                                EdgeRegister::Argument
                                                    | EdgeRegister::Case
                                                    | EdgeRegister::Structural
                                            )
                                        {
                                            found = true;
                                        }
                                    });
                                    found
                                }));
                    if !used_in_body && !used_in_term {
                        return true;
                    }
                    prev_lookback_def = if check_lookback && is_lookback_tail_producer_kind(inst) {
                        inst.operands.last().map(|op| op.virtual_register)
                    } else {
                        None
                    };
                } else {
                    roots = IndependentRoots::default();
                    if check_lookback && !is_lookback_separator_inst(inst) {
                        prev_lookback_def = None;
                    }
                }
            }
            false
        };
        if actionable() {
            eligible.insert(index as u32);
            any = true;
        }
    }
    any
}

#[cfg(all(test, not(feature = "dag-bytes")))]
pub(super) fn has_actionable_aegraph_region(
    function: &SelectedFunction,
    architecture: Architecture,
    machine: &selected_instruction_analyses::FunctionMachineContext,
    model: &TargetCostModel,
    emit_rows: &EmitRows<'_>,
    has_ranges: bool,
) -> bool {
    collect_actionable_blocks(
        &mut selected_instructions::scratch::StampSet::new(),
        function,
        architecture,
        machine,
        model,
        emit_rows,
        has_ranges,
    )
}

#[cfg(test)]
pub(super) fn optimize_graph_body(
    function: &mut SelectedFunction,
    target: AeGraphTarget<'_>,
) -> bool {
    AeGraphBodyScratch::default().optimize_graph_body(function, target)
}

impl AeGraphBodyScratch {
    pub(super) fn optimize_graph_body(
        &mut self,
        function: &mut SelectedFunction,
        target: AeGraphTarget<'_>,
    ) -> bool {
        let body_scratch = self;
        let AeGraphTarget {
            environment,
            keys,
            gpr64_class,
            proved_value_ranges,
            model,
            machine,
            known_has_candidate,
            emit_rows: pre_resolved_emit_rows,
        } = target;
        let _scope = GraphScope(GRAPH_MACHINE.replace(Some(function.machine.get())));
        graph_event(format_args!(
            "graph exact={} revisit={} extended={} lookback={}",
            model.search.exact, model.search.revisit, model.search.extended, model.search.lookback
        ));
        let architecture = model.arch;
        if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
            return false;
        }
        let local_emit_rows;
        let emit_rows = match pre_resolved_emit_rows {
            Some(rows) => rows,
            None => {
                let Some(rows) = EmitRows::resolve(environment, keys, architecture) else {
                    #[cfg(feature = "dag-bytes")]
                    byte_sites::bypass(architecture, function, 'u');
                    return false;
                };
                local_emit_rows = rows;
                &local_emit_rows
            }
        };

        #[cfg(not(feature = "dag-bytes"))]
        let filter_blocks = {
            let _ = known_has_candidate;
            #[cfg(test)]
            let force_regions = body_scratch.force_regions;
            #[cfg(not(test))]
            let force_regions = false;
            if !force_regions
                && !collect_actionable_blocks(
                    &mut body_scratch.eligible_blocks,
                    function,
                    architecture,
                    machine,
                    model,
                    emit_rows,
                    proved_value_ranges.is_some(),
                )
            {
                return false;
            }
            !force_regions
        };
        #[cfg(feature = "dag-bytes")]
        let _ = known_has_candidate;

        let vreg_cap = function
            .virtual_registers
            .iter()
            .map(|r| r.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        if vreg_cap == 0 {
            #[cfg(feature = "dag-bytes")]
            byte_sites::bypass(architecture, function, 'n');
            return false;
        }
        // Dense per-vreg tables (zero HashMap/BTreeMap), reused via L2-trimmed scratch.
        let def_count = &mut body_scratch.def_count;
        def_count.clear();
        def_count.resize(vreg_cap, 0u32);
        let banks = &mut body_scratch.banks;
        // Both columns are overwritten for every dense register. Initialize
        // only holes if a pre-compaction function has sparse register IDs.
        banks.clear();
        banks.reserve(vreg_cap);
        let is_vec128 = &mut body_scratch.is_vec128;
        is_vec128.clear();
        is_vec128.reserve(vreg_cap);
        let known_consts = &mut body_scratch.known_consts;
        known_consts.clear();
        known_consts.resize(vreg_cap, None);
        let entry_ranges = &mut body_scratch.entry_ranges;
        entry_ranges.clear();
        entry_ranges.resize(vreg_cap, None);

        let total_uses = &mut body_scratch.total_uses;
        total_uses.clear();
        total_uses.resize(vreg_cap, 0u32);
        for vr in &function.virtual_registers {
            let idx = vr.id.0 as usize;
            let bank = emit_rows.value_bank(vr);
            if idx == banks.len() {
                banks.push(bank);
                is_vec128.push(bank == Some(RegFileClass::Vec128));
            } else {
                if idx >= banks.len() {
                    banks.resize(idx + 1, None);
                    is_vec128.resize(idx + 1, false);
                }
                banks[idx] = bank;
                is_vec128[idx] = bank == Some(RegFileClass::Vec128);
            }
            if vr.origin.is_entry_defined()
                || vr.entry_fixed_view.is_some()
                || matches!(vr.origin, VirtualRegisterOrigin::BlockParameter { .. })
            {
                def_count[idx] = def_count[idx].saturating_add(1);
            }
            if let Some(ranges) = proved_value_ranges
                && let VirtualRegisterOrigin::EntryParameter { source_value, .. } = vr.origin
            {
                // A packed range bounds each lane, independently of the scalar ABI word.
                entry_ranges[idx] = if matches!(
                    banks[idx],
                    Some(RegFileClass::Vec128 | RegFileClass::Vec256 | RegFileClass::Vec512)
                ) {
                    ranges
                        .checked
                        .and_then(|checked| checked.parameter(source_value))
                } else {
                    ranges.incoming(vr)
                };
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
                let vr_idx = vr.id.0 as usize;
                if vr_idx < vreg_cap {
                    total_uses[vr_idx] = total_uses[vr_idx].saturating_add(1);
                }
                let target_index = register.0 as usize;
                if target_index < vreg_cap {
                    total_uses[target_index] = total_uses[target_index].saturating_add(1);
                }
            }
        }
        for slot in &function.local_storage_slots {
            if let LocalStorageSlotId::Spill { register } = slot.id {
                let idx = register.0 as usize;
                if idx < vreg_cap {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
        }
        for access in &function.memory_accesses {
            if let Some(register) = spill_register_of_memory_access(access.role) {
                let idx = register.0 as usize;
                if idx < vreg_cap {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
        }
        let is_edge_transfer_argument = &mut body_scratch.is_edge_transfer_arg;
        is_edge_transfer_argument.clear();
        is_edge_transfer_argument.resize(vreg_cap, false);
        let initial_def_instruction = &mut body_scratch.initial_def_inst;
        initial_def_instruction.clear();
        initial_def_instruction.resize(vreg_cap, None);
        let mut next_inst_id = 0u32;
        let mut has_foreign_call = false;

        for block in &function.blocks {
            for inst in &block.instructions {
                // Refuse malformed transfer chains before region splitting can
                // separate an invalid producer from a deletable suffix.
                if (matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.constraint != emit_rows.copy_key)
                    || (matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                        && inst.constraint != emit_rows.mat_key)
                {
                    return false;
                }
                next_inst_id = next_inst_id.max(inst.id.0.saturating_add(1));
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                ) {
                    has_foreign_call = true;
                }
                for op in &inst.operands {
                    let idx = op.virtual_register.0 as usize;
                    if idx >= vreg_cap {
                        continue;
                    }
                    if op.access.writes() {
                        def_count[idx] = def_count[idx].saturating_add(1);
                        initial_def_instruction[idx] = Some(inst.id);
                    }
                    if op.access.reads() {
                        total_uses[idx] = total_uses[idx].saturating_add(1);
                    }
                }
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && let Some(c) = integer_value_to_u64(value.into_integer_value())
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
                            EdgeRegister::Argument | EdgeRegister::Case => {
                                total_uses[idx] = total_uses[idx].saturating_add(1);
                                is_edge_transfer_argument[idx] = true;
                            }
                            EdgeRegister::Structural => {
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

        if let Some(ranges) = proved_value_ranges {
            ranges.normalized(function, |source, destination, range| {
                if def_count[source.0 as usize] == 1 && def_count[destination.0 as usize] == 1 {
                    entry_ranges[destination.0 as usize] = Some(range);
                }
            });
            if let Some(selected_ranges) = ranges.selected() {
                for &(vreg, range) in selected_ranges.register_ranges.iter() {
                    let idx = vreg.0 as usize;
                    if idx < vreg_cap && def_count[idx] == 1 {
                        entry_ranges[idx] = Some(match entry_ranges[idx] {
                            Some(existing) => {
                                if matches!(
                                    banks[idx],
                                    Some(
                                        RegFileClass::Vec128
                                            | RegFileClass::Vec256
                                            | RegFileClass::Vec512
                                    )
                                ) {
                                    egraph::refine_unknown_vector_lane_range(existing, range)
                                } else {
                                    egraph::refine_word_range(existing, range)
                                }
                            }
                            None => range,
                        });
                    }
                }
            }
        }

        // Forward single-def SSA interval propagation across blocks and pure-region
        // barriers so loop bodies and multi-region blocks preserve proved scalar and
        // SIMD lane ranges on `External` / `ExternalVec` leaves.
        let entry_range_lanes = &mut body_scratch.entry_range_lanes;
        entry_range_lanes.clear();
        entry_range_lanes.resize(vreg_cap, VectorLaneWidth::Any);
        propagate_function_vreg_ranges(
            function,
            def_count,
            is_vec128,
            entry_ranges,
            entry_range_lanes,
        );

        // Sorted barrier instruction IDs from memory_accesses, boundary_settlements,
        // normalized_foreign_calls, and non-entry-live-in virtual registers whose
        // origin anchors an unrelated instruction (so rewriting a pure region never
        // orphans their origin).
        let protected_foreign_ops = &mut body_scratch.protected_foreign_ops;
        protected_foreign_ops.clear();
        if has_foreign_call || !function.normalized_foreign_calls.is_empty() {
            crate::selected_rewrites::vector_promotion::cleanup::collect_protected_foreign_ops_into(
                function,
                protected_foreign_ops,
            );
        }
        let mem_inst_ids = &mut body_scratch.mem_inst_ids;
        mem_inst_ids.clear();
        mem_inst_ids.extend(function.memory_accesses.iter().map(|a| a.instruction));
        for vr in &function.virtual_registers {
            if vr.entry_fixed_view.is_none()
                && let Some(anchor) = vr.origin.origin_instruction()
                && initial_def_instruction
                    .get(vr.id.0 as usize)
                    .copied()
                    .flatten()
                    != Some(anchor)
            {
                mem_inst_ids.push(anchor);
            }
        }
        if !function.normalized_foreign_calls.is_empty() {
            mem_inst_ids.extend(
            crate::selected_rewrites::vector_promotion::cleanup::collect_protected_foreign_return_transport_inst_ids(
                function,
            ),
        );
        }
        if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
            mem_inst_ids.sort_unstable();
        }
        mem_inst_ids.dedup();

        let has_settlements = !function.boundary_settlements.is_empty();

        #[cfg(feature = "dag-bytes")]
        let visit = byte_sites::inventory(
            architecture,
            function,
            proved_value_ranges.and_then(|ranges| ranges.checked),
            |block, instruction| {
                is_pure_aegraph_inst(
                    instruction,
                    def_count,
                    banks,
                    available(machine, block),
                    is_edge_transfer_argument,
                    mem_inst_ids,
                    protected_foreign_ops,
                    emit_rows,
                )
            },
        );

        let mut next_vreg_id = vreg_cap as u32;
        let new_scratch_vregs = &mut body_scratch.new_scratch_vregs;
        new_scratch_vregs.clear();
        let region_scratch = &mut body_scratch.region_scratch;
        let mut fn_implicit_liveness: Option<FunctionImplicitLiveness> = None;
        let live_implicit = &mut body_scratch.live_implicit;
        let saved_ranges = &mut body_scratch.saved_ranges;
        saved_ranges.clear();
        let mut block_hotness: Option<selected_instruction_analyses::BlockHotness> = None;
        let mut any_changed = false;

        for block_index in 0..function.blocks.len() {
            // A single dead root or a range-sensitive operation can still
            // rewrite. Reuse the proof from admission, not a length cutoff.
            #[cfg(not(feature = "dag-bytes"))]
            if filter_blocks && !body_scratch.eligible_blocks.contains(block_index as u32) {
                continue;
            }
            if has_settlements
                && function
                    .boundary_settlements
                    .iter()
                    .any(|bs| bs.block == function.blocks[block_index].id)
            {
                continue;
            }
            let available_features = available(machine, function.blocks[block_index].id);
            let features = if architecture == Architecture::X86_64 {
                available_features.x86_features()
            } else {
                target::X86FeatureSet::EMPTY
            };
            if architecture == Architecture::X86_64 {
                use super::dp_extract::bitwise;
                use crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op;
                let block = &function.blocks[block_index];
                if bitwise::has_any_eligible_feature(features)
                    && block
                        .instructions
                        .iter()
                        .skip(1)
                        .any(|row| bitwise::eligible_root(row.kind, features))
                {
                    live_implicit.populate(
                        block,
                        fn_implicit_liveness.get_or_insert_with(|| {
                            FunctionImplicitLiveness::compute(&function.blocks)
                        }),
                    );
                    let facts = bitwise::Facts {
                        features,
                        uses: total_uses,
                        definitions: def_count,
                        constants: known_consts,
                        ranges: entry_ranges,
                        live: live_implicit,
                        environment,
                    };
                    if let Some(replacement) = facts.extract(&block.instructions, |row| {
                        is_edge_transfer_argument
                            [row.operands.last().unwrap().virtual_register.0 as usize]
                            || mem_inst_ids.binary_search(&row.id).is_ok()
                            || has_protected_foreign_op(row, protected_foreign_ops)
                    }) {
                        function.blocks[block_index].instructions = replacement;
                        any_changed = true;
                    }
                }
            }
            let block_len = function.blocks[block_index].instructions.len();
            if block_len == 0 {
                continue;
            }

            // Skip blocks that contain no pure aegraph instructions before computing
            // implicit-unit liveness, block hotness, or allocating region scratch.
            let Some(first_pure) =
                function.blocks[block_index]
                    .instructions
                    .iter()
                    .position(|inst| {
                        is_pure_aegraph_inst(
                            inst,
                            def_count,
                            banks,
                            available_features,
                            is_edge_transfer_argument,
                            mem_inst_ids,
                            protected_foreign_ops,
                            emit_rows,
                        )
                    })
            else {
                continue;
            };
            let hotness = block_hotness.get_or_insert_with(|| machine.block_hotness(function));
            let block_model = model
                .at_block(machine, function.blocks[block_index].id)
                .for_hot_scalar(hotness.is_hot(block_index));
            let model = &block_model;

            // Apply the selector's guard facts only after function-wide propagation.
            // The graph may combine regions within this block. No other block can
            // use these refinements, even if it reads the same single-def register.
            if let Some(selected) = proved_value_ranges.and_then(EntryRanges::selected) {
                for &(register, bound) in
                    selected.block_refinements(function.blocks[block_index].id)
                {
                    let index = register.0 as usize;
                    if def_count.get(index) != Some(&1) {
                        continue;
                    }
                    let previous = entry_ranges[index];
                    let previous_lane = entry_range_lanes[index];
                    let (refined, refined_lane) = if matches!(
                        banks[index],
                        Some(RegFileClass::Vec128 | RegFileClass::Vec256 | RegFileClass::Vec512)
                    ) {
                        egraph::merge_lane_tagged_range(
                            previous,
                            previous_lane,
                            bound,
                            VectorLaneWidth::Any,
                            None,
                        )
                    } else {
                        let merged = match previous {
                            Some(existing) => Some(egraph::refine_word_range(existing, bound)),
                            None => Some(bound),
                        };
                        (merged, VectorLaneWidth::Any)
                    };
                    if refined != previous || refined_lane != previous_lane {
                        saved_ranges.push((index, previous, previous_lane));
                        entry_ranges[index] = refined;
                        entry_range_lanes[index] = refined_lane;
                    }
                }
            }

            let mut block_prepared = false;
            fn ensure_block_prepared<'scratch>(
                block_prepared: &mut bool,
                vreg_cap: usize,
                blocks: &selected_instructions::SelectedBlocks,
                block_idx: usize,
                region_scratch: &'scratch mut Option<RegionScratch>,
                fn_implicit_liveness: &mut Option<FunctionImplicitLiveness>,
                live_implicit: &mut LiveImplicitUnits,
            ) -> &'scratch mut RegionScratch {
                let scratch = region_scratch.get_or_insert_with(|| RegionScratch::new(vreg_cap));
                if !*block_prepared {
                    scratch.prepare(vreg_cap);
                    let fn_liveness = fn_implicit_liveness
                        .get_or_insert_with(|| FunctionImplicitLiveness::compute(blocks));
                    live_implicit.populate(&blocks[block_idx], fn_liveness);
                    *block_prepared = true;
                }
                scratch
            }

            // Partition block into maximal pure regions separated by barriers.
            // Allocate `new_block_insts` lazily on the first rewritten region so
            // unchanged blocks incur zero instruction clones or Vec allocations.
            let mut new_block_insts: Option<Vec<SelectedInstruction>> = None;
            let mut previous_end = 0;
            let mut instruction_index = first_pure;

            while instruction_index < block_len {
                if !is_pure_aegraph_inst(
                    &function.blocks[block_index].instructions[instruction_index],
                    def_count,
                    banks,
                    available_features,
                    is_edge_transfer_argument,
                    mem_inst_ids,
                    protected_foreign_ops,
                    emit_rows,
                ) {
                    if let Some(out) = &mut new_block_insts {
                        out.push(
                            function.blocks[block_index].instructions[instruction_index].clone(),
                        );
                    }
                    instruction_index += 1;
                    continue;
                }

                let start = instruction_index;
                // Keep scalar producers outside wide SIMD schedules. XMM, YMM and ZMM
                // expressions share a register budget. Reductions returning
                // GPRs can share with other scalar producers.
                let first = &function.blocks[block_index].instructions[start];
                let scalar_result = |instruction: &SelectedInstruction| {
                    instruction.operands.last().is_some_and(|destination| {
                        banks[destination.virtual_register.0 as usize] == Some(RegFileClass::Gpr)
                    })
                };
                let mut has_scalar = scalar_result(first);
                let mut wide_region = !has_scalar && wide_vector(first.kind);
                let mut region_has_select = matches!(
                    function.blocks[block_index].instructions[instruction_index].kind,
                    SelectedInstructionKind::SelectI64 { .. }
                );
                let mut reads_implicit = !first.implicit_uses.is_empty();
                let mut region_has_clobber = !function.blocks[block_index].instructions
                    [instruction_index]
                    .clobbers
                    .is_empty();
                instruction_index += 1;
                while instruction_index < block_len
                    && is_pure_aegraph_inst(
                        &function.blocks[block_index].instructions[instruction_index],
                        def_count,
                        banks,
                        available_features,
                        is_edge_transfer_argument,
                        mem_inst_ids,
                        protected_foreign_ops,
                        emit_rows,
                    )
                {
                    let next = &function.blocks[block_index].instructions[instruction_index];
                    let next_scalar = scalar_result(next);
                    let next_wide = !next_scalar && wide_vector(next.kind);
                    if (wide_region && next_scalar) || (has_scalar && next_wide) {
                        break;
                    }
                    let next_is_select = matches!(
                        function.blocks[block_index].instructions[instruction_index].kind,
                        SelectedInstructionKind::SelectI64 { .. }
                    );
                    let next_clobbers = !function.blocks[block_index].instructions
                        [instruction_index]
                        .clobbers
                        .is_empty();
                    // Keep incoming flags and floating-point control invariant
                    // over every schedule admitted for this region.
                    if (reads_implicit && next_clobbers)
                        || (region_has_clobber && !next.implicit_uses.is_empty())
                    {
                        break;
                    }
                    has_scalar |= next_scalar;
                    wide_region |= next_wide;
                    reads_implicit |= !next.implicit_uses.is_empty();
                    region_has_select |= next_is_select;
                    region_has_clobber |= next_clobbers;
                    instruction_index += 1;
                }
                let end = instruction_index;

                let region_slice = &function.blocks[block_index].instructions[start..end];
                #[cfg(feature = "dag-bytes")]
                let live_units_collected = false;
                #[cfg(not(feature = "dag-bytes"))]
                let mut live_units_collected = false;
                #[cfg(not(feature = "dag-bytes"))]
                if region_slice.len() == 1
                    && (!model.search.lookback || !region_has_select)
                    && super::region::is_irreducible_single_inst(
                        &region_slice[0],
                        vreg_cap,
                        total_uses,
                        known_consts,
                        entry_ranges,
                        is_vec128,
                        model,
                    )
                {
                    let can_skip = if !model.search.lookback
                        || !visibility::may_have_foldable_tail(
                            &function.blocks[block_index].instructions,
                            previous_end,
                            start,
                            region_slice,
                            total_uses,
                        ) {
                        true
                    } else {
                        let scratch = ensure_block_prepared(
                            &mut block_prepared,
                            vreg_cap,
                            &function.blocks,
                            block_index,
                            region_scratch,
                            &mut fn_implicit_liveness,
                            live_implicit,
                        );
                        live_implicit.collect_region_units(
                            start,
                            end,
                            region_slice,
                            &mut scratch.region_live_units,
                        );
                        live_units_collected = true;
                        visibility::foldable_tail(
                            &function.blocks[block_index].instructions,
                            previous_end,
                            start,
                            region_slice,
                            new_block_insts.as_deref(),
                            def_count,
                            total_uses,
                            is_edge_transfer_argument,
                            live_implicit,
                            protected_foreign_ops,
                        )
                        .is_none()
                    };
                    if can_skip {
                        previous_end = end;
                        if let Some(out) = &mut new_block_insts {
                            out.extend(region_slice.iter().cloned());
                        }
                        continue;
                    }
                }
                let scratch = ensure_block_prepared(
                    &mut block_prepared,
                    vreg_cap,
                    &function.blocks,
                    block_index,
                    region_scratch,
                    &mut fn_implicit_liveness,
                    live_implicit,
                );
                if !live_units_collected {
                    live_implicit.collect_region_units(
                        start,
                        end,
                        region_slice,
                        &mut scratch.region_live_units,
                    );
                }
                let known_flags = if region_has_select
                    && start > 0
                    && let Some((_, select_row)) = emit_rows.select_key
                {
                    known_flag_outcome_from_compare(
                        &function.blocks[block_index].instructions[start - 1],
                        known_consts,
                        def_count,
                        &select_row.implicit_uses,
                    )
                } else {
                    None
                };

                #[cfg(feature = "dag-bytes")]
                let mut capture = byte_capture::Capture::default();
                #[cfg(feature = "dag-bytes")]
                capture.begin(
                    &function.payloads,
                    architecture,
                    region_slice,
                    total_uses,
                    known_consts,
                    &scratch.region_live_units,
                    gpr64_class,
                );
                let wide_model;
                let model = if wide_region {
                    wide_model = model.for_wide_region();
                    &wide_model
                } else {
                    model
                };
                let mut solve =
                    |input: &[SelectedInstruction],
                     instruction_id: &mut u32,
                     register_id: &mut u32,
                     registers: &mut Vec<VirtualRegister>,
                     #[cfg(feature = "dag-bytes")] trace: bool| {
                        scratch.optimize_pure_region(
                            input,
                            RegionContext {
                                known_flags,
                                virtual_register_capacity: vreg_cap,
                                total_uses,
                                known_consts,
                                entry_ranges,
                                entry_range_lanes: Some(entry_range_lanes),
                                is_vec128,
                                banks,
                                features: available_features,
                                emit_rows,
                                model,
                                gpr64_class,
                            },
                            (instruction_id, register_id),
                            registers,
                            #[cfg(feature = "dag-bytes")]
                            trace.then_some(&mut capture),
                        )
                    };
                // Charge the fallback after local optimization. A fold must save
                // a real instruction even if the local plan already simplified.
                let mut trial_instruction = next_inst_id;
                let mut trial_register = next_vreg_id;
                let register_start = new_scratch_vregs.len();
                let mut selected = solve(
                    region_slice,
                    &mut next_inst_id,
                    &mut next_vreg_id,
                    new_scratch_vregs,
                    #[cfg(feature = "dag-bytes")]
                    true,
                );
                if model.search.lookback && !wide_region && !region_has_select {
                    graph_event(format_args!("lookback eligible"));
                }
                if model.search.lookback
                    && !wide_region
                    && !region_has_select
                    && let Some(position) = visibility::foldable_tail(
                        &function.blocks[block_index].instructions,
                        previous_end,
                        start,
                        region_slice,
                        new_block_insts.as_deref(),
                        def_count,
                        total_uses,
                        is_edge_transfer_argument,
                        live_implicit,
                        protected_foreign_ops,
                    )
                {
                    let instructions = &function.blocks[block_index].instructions;
                    graph_event(format_args!("lookback candidate"));
                    let mut combined = Vec::with_capacity(region_slice.len() + 1);
                    combined.push(instructions[position].clone());
                    combined.extend_from_slice(region_slice);
                    let mut trial_registers = Vec::new();
                    let (local_count, local_saving) = selected
                        .as_ref()
                        .map_or((region_slice.len(), 0), |(plan, saved)| {
                            (plan.len(), *saved)
                        });
                    if let Some((folded, saving)) = solve(
                        &combined,
                        &mut trial_instruction,
                        &mut trial_register,
                        &mut trial_registers,
                        #[cfg(feature = "dag-bytes")]
                        false,
                    ) && folded.len() <= local_count
                        && saving >= local_saving
                        && trial_register <= next_vreg_id
                    {
                        // Commit only the winner. The original producer is removed
                        // from the prefix, leaving every separator where it was.
                        let prefix =
                            new_block_insts.get_or_insert_with(|| instructions[..start].to_vec());
                        prefix.remove(prefix.len() - (start - position));
                        new_scratch_vregs.truncate(register_start);
                        new_scratch_vregs.extend(trial_registers);
                        next_inst_id = trial_instruction;
                        next_vreg_id = trial_register;
                        #[cfg(feature = "dag-bytes")]
                        {
                            capture.joined = true;
                        }
                        graph_event(format_args!("lookback improved"));
                        selected = Some((folded, saving));
                    }
                }
                previous_end = end;
                #[cfg(feature = "dag-bytes")]
                capture.finish(
                    &function.payloads,
                    model.arch,
                    (visit, block_index, start),
                    region_slice,
                    selected.as_ref().map(|(rows, _)| rows.as_slice()),
                );
                if let Some((rewritten, _)) = selected {
                    if wide_region {
                        graph_event(format_args!("aegraph vec256 optimized"));
                    }
                    let out = new_block_insts.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(block_len);
                        v.extend_from_slice(&function.blocks[block_index].instructions[..start]);
                        v
                    });
                    out.extend(rewritten);
                } else if let Some(out) = &mut new_block_insts {
                    out.extend(region_slice.iter().cloned());
                }
            }
            for (index, previous, previous_lane) in saved_ranges.drain(..).rev() {
                entry_ranges[index] = previous;
                entry_range_lanes[index] = previous_lane;
            }
            if let Some(insts) = new_block_insts {
                function.blocks[block_index].instructions = insts;
                any_changed = true;
            }
        }

        if any_changed {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            if !new_scratch_vregs.is_empty() {
                contracts.virtual_registers.append(new_scratch_vregs);
            }
            // Sync every instruction-origin virtual register to its surviving defining
            // instruction ID so downstream compaction (`prune_dead_metadata` /
            // `renumber_function`) never drops a live virtual register whose original
            // instruction was rewritten or replaced. Entry live-in registers
            // (`entry_fixed_view.is_some()`, such as indirect aggregate-return
            // `AbiTransport` pointers) have no defining instruction in the body; if
            // their anchor instruction was folded away, re-anchor them to the entry
            // block's first surviving instruction.
            let total_vregs = next_vreg_id as usize;
            let defining_instruction = &mut body_scratch.defining_inst;
            defining_instruction.clear();
            defining_instruction.resize(total_vregs, None);
            let surviving_insts = &mut body_scratch.surviving_insts;
            surviving_insts.clear();
            surviving_insts.resize(next_inst_id as usize, false);
            for block in &function.blocks {
                for inst in &block.instructions {
                    if let Some(slot) = surviving_insts.get_mut(inst.id.0 as usize) {
                        *slot = true;
                    }
                    let sync_operand = !matches!(
                        inst.kind,
                        SelectedInstructionKind::CallAggregate { .. }
                            | SelectedInstructionKind::CallScalar { .. }
                            | SelectedInstructionKind::CallUnit { .. }
                            | SelectedInstructionKind::NormalizedForeignCall { .. }
                    );
                    for op in &inst.operands {
                        if op.access.writes() {
                            let idx = op.virtual_register.0 as usize;
                            if idx < total_vregs {
                                defining_instruction[idx] =
                                    Some((inst.id, sync_operand.then_some(op.operand)));
                            }
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                if let Some(slot) = surviving_insts.get_mut(term.id.0 as usize) {
                    *slot = true;
                }
            }
            let entry_anchor_instruction = function
                .blocks
                .iter()
                .find(|block| block.id == function.entry_block)
                .or_else(|| function.blocks.first())
                .map(|block| {
                    block.instructions.first().map_or_else(
                        || terminator_instruction(&block.terminator).id,
                        |inst| inst.id,
                    )
                });
            for vr in &mut contracts.virtual_registers {
                let idx = vr.id.0 as usize;
                let replacement = if let Some((def_id, def_operand)) =
                    defining_instruction.get(idx).copied().flatten()
                {
                    Some((def_id, def_operand))
                } else if vr.entry_fixed_view.is_some()
                    && let Some(old_anchor) = vr.origin.origin_instruction()
                    && !surviving_insts
                        .get(old_anchor.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    entry_anchor_instruction.map(|id| (id, None))
                } else {
                    None
                };
                if let Some((new_inst_id, new_operand)) = replacement {
                    match &mut vr.origin {
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction,
                            operand,
                        } => {
                            *instruction = new_inst_id;
                            if let Some(op_index) = new_operand {
                                *operand = op_index;
                            }
                        }
                        VirtualRegisterOrigin::InstructionResult { instruction, .. }
                        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                        | VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                            *instruction = new_inst_id;
                        }
                        VirtualRegisterOrigin::ActivationOwner
                        | VirtualRegisterOrigin::StructuralParameter { .. }
                        | VirtualRegisterOrigin::EntryParameter { .. }
                        | VirtualRegisterOrigin::BlockParameter { .. } => {}
                    }
                }
            }
        }
        body_scratch.trim_to_l2_budget();
        any_changed
    }
}

thread_local! { static GRAPH_MACHINE: std::cell::Cell<Option<u64>> = const {std::cell::Cell::new(None)}; }
struct GraphScope(Option<u64>);
impl Drop for GraphScope {
    fn drop(&mut self) {
        GRAPH_MACHINE.set(self.0);
    }
}
pub(super) fn graph_event(event: std::fmt::Arguments<'_>) {
    if let Some(machine) = GRAPH_MACHINE.get() {
        worker_budget::record_event(machine, event);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedTerminator,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    #[test]
    fn optimize_graph_body_preserves_spill_slot_vregs_and_dead_region_work() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);

        let build = |with_spill_slot: bool, with_work: bool| {
            let mut prov = SelectedInstructionProvenance::default();
            if with_work {
                let op_id = OperationId::new(1).unwrap();
                prov.extend_operations([op_id]);
                prov.push_work(WorkSettlement {
                    site: PsiProvenance::Operation(op_id),
                    units: 1,
                });
            }
            let local_storage_slots = if with_spill_slot {
                vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(0),
                    },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(0),
                        },
                    ),
                }]
            } else {
                Vec::new()
            };
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    }],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(42),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: prov,
                    }],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        let mut dead_plain = build(false, false);
        let machine =
            selected_instruction_analyses::FunctionMachineContext::baseline(&dead_plain, &env);
        let aegraph_target = AeGraphTarget {
            environment: &env,
            keys: &keys,
            gpr64_class: gpr_class,
            proved_value_ranges: None,
            model: &model,
            machine: &machine,
            known_has_candidate: false,
            emit_rows: None,
        };
        assert!(
            optimize_graph_body(&mut dead_plain, aegraph_target),
            "unreferenced dead pure instruction with empty provenance should be eliminated"
        );
        assert!(dead_plain.blocks[0].instructions.is_empty());

        let mut spill_pinned = build(true, false);
        assert!(
            !optimize_graph_body(&mut spill_pinned, aegraph_target),
            "register referenced by LocalStorageSlotId::Spill must not be treated as dead"
        );
        assert_eq!(spill_pinned.blocks[0].instructions.len(), 1);

        let mut with_work = build(false, true);
        assert!(
            !optimize_graph_body(&mut with_work, aegraph_target),
            "dead pure region carrying work/operation provenance must not be silently dropped"
        );
        assert_eq!(with_work.blocks[0].instructions.len(), 1);
    }

    #[test]
    fn optimize_graph_body_syncs_instruction_scratch_operand_index_after_rewrite() {
        let target = NativeTarget::linux_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let model = TargetCostModel::for_architecture(target.architecture);

        // v1 = MaterializeI64(7), v2 = WrappingAddI64(v0, v1) -> folds to WrappingAddI64Immediate(v0, 7 -> v2).
        // v2 starts with InstructionScratch { instruction: 2, operand: 2 } and must sync to operand: 1.
        let mut func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(7),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::WrappingAddI64,
                        constraint: keys.add_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                        clobbers: (add_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Use,
                            class: gpr_class,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let machine = selected_instruction_analyses::FunctionMachineContext::baseline(&func, &env);
        assert!(optimize_graph_body(
            &mut func,
            AeGraphTarget {
                environment: &env,
                keys: &keys,
                gpr64_class: gpr_class,
                proved_value_ranges: None,
                model: &model,
                machine: &machine,
                known_has_candidate: false,
                emit_rows: None,
            },
        ));
        assert_eq!(func.blocks[0].instructions.len(), 1);
        let rewritten = &func.blocks[0].instructions[0];
        assert!(matches!(
            rewritten.kind,
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 7 }
        ));
        assert_eq!(
            func.virtual_registers[2].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: rewritten.id,
                operand: 1,
            },
            "InstructionScratch operand index must track the rewritten instruction's Def operand"
        );
    }

    #[test]
    fn optimize_graph_body_preserves_call_aggregate_scratch_limb_operand_indices() {
        let target = NativeTarget::linux_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let call_key = keys.call_aggregate[0];
        let call_row = env.constraint(call_key).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let model = TargetCostModel::for_architecture(target.architecture);

        // CallAggregate carries wide-integer limb result scratches with canonical
        // 1-based limb indices (`operand: 1, 2`) even when physical operands sit at
        // positions 2 and 3 after two input operands.
        let mut func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(4),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(7),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::WrappingAddI64,
                        constraint: keys.add_i64,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(1),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                        clobbers: (add_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::CallAggregate {
                            target: selected_instructions::SelectedCallTarget::Machine(
                                MachineId::new(2).unwrap(),
                            ),
                        },
                        constraint: call_key,
                        operands: (vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: VirtualRegisterId(0),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: VirtualRegisterId(2),
                                access: RegisterOperandAccess::Use,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: VirtualRegisterId(3),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 3,
                                virtual_register: VirtualRegisterId(4),
                                access: RegisterOperandAccess::Def,
                                class: gpr_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ])
                        .into(),
                        implicit_uses: (call_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (call_row.implicit_defs.as_slice()).into(),
                        clobbers: (call_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let machine = selected_instruction_analyses::FunctionMachineContext::baseline(&func, &env);
        assert!(optimize_graph_body(
            &mut func,
            AeGraphTarget {
                environment: &env,
                keys: &keys,
                gpr64_class: gpr_class,
                proved_value_ranges: None,
                model: &model,
                machine: &machine,
                known_has_candidate: false,
                emit_rows: None,
            },
        ));
        assert_eq!(
            func.virtual_registers[2].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 1,
            },
            "non-call InstructionScratch operand index must still sync"
        );
        assert_eq!(
            func.virtual_registers[3].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 1,
            },
            "CallAggregate first wide-limb scratch must retain canonical 1-based operand index 1"
        );
        assert_eq!(
            func.virtual_registers[4].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(3),
                operand: 2,
            },
            "CallAggregate second wide-limb scratch must retain canonical 1-based operand index 2"
        );
    }
}
