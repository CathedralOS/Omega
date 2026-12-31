// Dominance- and branch-scoped closed-interval (`ValueRange`) propagation over SSA
// `LegalizedScalarFunction` blocks.
//
// We seed entry parameters from Stage 03's `ProvedValueRanges` (and internal call
// results from callee `ensures` return ranges), normalize reachable `Conditional`
// branch guards once in `guards::GuardComparisons`, and resolve path-local order
// relations in `relations::ComparisonFacts` before running a forward abstract
// interpretation in reverse post-order (RPO). Acyclic CFGs converge in a single
// topological pass; cyclic CFGs use an RPO-ordered two-pass worklist with
// loop-header widening (`MAX_WIDEN_ITERS`) followed by bounded narrowing
// (`MAX_NARROW_ITERS`) so induction variables converge to tight body intervals
// (e.g., `i in [0, 63]` inside `while i < 64`). Surviving per-block refinements
// that strictly narrow a value's definition-site range are packed into flat CSR
// arrays queried through `queries.rs`.

// Scope boundary (invariant-window and mutable-place rule): we only track immutable
// SSA `ValueId`s. Mutable place reads (`PrimitiveScalarRead`,
// `StructuralScalarFieldRead`, memory/atomic loads) always produce a fresh `ValueId`
// bounded strictly by its declared scalar carrier type — we never narrow across
// stores or invariant windows. At CFG merges and block parameters we always join
// with convex hull (`ValueRange::union`), never intersection.

mod guards;
mod queries;
mod relations;

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::value_slots::ValueSlots;
use guards::{EdgeGuard, GuardComparison, GuardComparisons};
pub(crate) use queries::{BooleanGuard, BooleanGuards};

use legalized_operations::{
    LegalizedExactIntegerOperator, LegalizedSaturatingOperator, LegalizedScalarComparison,
    LegalizedScalarInstructionKind, LegalizedScalarTerminator,
};
use operation_evidence::value_ranges::{MachineValueRanges, ProvedValueRanges, ValueRange};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, OperationId, ScalarBitOperation, ValueId,
};
use target_vocabulary::arithmetic::fixed_integer_word;

const MAX_WIDEN_ITERS: usize = 16;
const MAX_NARROW_ITERS: usize = 2;

#[derive(Clone, Copy)]
enum ConditionDef {
    BooleanEquality(BooleanGuard),
    Compare {
        block: u32,
        predicate: LegalizedScalarComparison,
        left: ValueId,
        right: ValueId,
    },
    Not(ValueId),
    And(ValueId, ValueId),
    Or(ValueId, ValueId),
}

struct OutgoingEdge {
    target: u32,
    binding_start: u32,
    binding_end: u32,
    guard: EdgeGuard,
}

/// Dominance- and branch-scoped proved integer intervals for one
/// `LegalizedScalarFunction`.
#[derive(Default, Debug, Clone)]
pub(crate) struct ScopedValueRanges {
    pub(crate) boolean_guards: BooleanGuards,
    /// Definition-site range for each immutable SSA `ValueId` (sorted).
    def_ranges: Vec<(ValueId, ValueRange)>,
    /// Flat CSR per-block strictly narrower branch-guard refinements (empty
    /// when no block carries refinements; each block slice sorted by `ValueId`).
    block_refinement_offsets: Vec<u32>,
    block_refinement_entries: Vec<(ValueId, ValueRange)>,
    /// Sorted map from `OperationId` to its owning block index in `source.blocks`.
    op_blocks: Vec<(OperationId, u32)>,
    sealed_comparisons: Vec<(
        ValueId,
        bool,
        optimization_core::AcceptedObligationFactIdentity,
    )>, // Sorted by comparison result ValueId; carries exact proof witness for sealed index bounds.
}

impl ScopedValueRanges {
    #[cfg(test)]
    pub(crate) fn analyze(
        source: &crate::test_support::fixtures::FunctionFixture,
        machine_ranges: Option<&MachineValueRanges>,
        all_proved_ranges: Option<&ProvedValueRanges>,
    ) -> Self {
        let mut scratch = ScopedRangesScratch::default();
        Self::analyze_with_scratch(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(source.clone()),
            ),
            machine_ranges,
            all_proved_ranges,
            &mut scratch,
        )
    }

    pub(crate) fn analyze_with_scratch(
        source: &legalized_operations::native_geometry::NativeBody<'_>,
        machine_ranges: Option<&MachineValueRanges>,
        all_proved_ranges: Option<&ProvedValueRanges>,
        scratch: &mut ScopedRangesScratch,
    ) -> Self {
        let num_blocks = source.blocks.len();
        if num_blocks == 0 || num_blocks >= u32::MAX as usize {
            return Self::default();
        }
        let Some(entry_idx) = source.block_index(source.entry_block) else {
            return Self::default();
        };
        let entry_u32 = entry_idx as u32;

        let boolean_guards = BooleanGuards::analyze(source);

        // Compute RPO, reachability (`dfs_state[b] != 0`), and loop headers via indexed DFS from `entry_idx`.
        compute_cfg_order_into(source, entry_idx, scratch);
        let ScopedRangesScratch {
            rpo,
            is_loop_header,
            value_entries,
            dfs_state,
            outgoing_offsets,
            outgoing_edges,
            edge_bindings,
            incoming_offsets,
            edge_binding_ranges,
            visited_block,
            refined_scratch,
            next_refinements_scratch,
            ..
        } = scratch;
        let dfs_state: &[u8] = dfs_state;
        let rpo = &*rpo;
        let is_loop_header = &*is_loop_header;
        let any_loop_header = is_loop_header.iter().any(|&is_header| is_header);

        // Single fused pass over RPO collecting condition definitions, sealed
        // comparisons, and ranged SSA value carriers.
        let sealed_orders = all_proved_ranges
            .map(|ranges| ranges.sealed_index_orders(source.machine))
            .unwrap_or_default();
        let mut analysis = Self::default();
        let mut cond_defs: Vec<(ValueId, ConditionDef)> = Vec::new();
        value_entries.clear();
        for parameter in &source.parameters {
            if let Some(carrier) = carrier_range(parameter.scalar_type) {
                value_entries.push(ValueSlotEntry::new(parameter.value, carrier));
            }
        }
        if let Some(ranges) = machine_ranges {
            for &(value, range) in &ranges.parameters {
                value_entries.push(ValueSlotEntry::new(value, range));
            }
        }
        for &b_u32 in rpo.iter() {
            let b_idx = b_u32 as usize;
            let block = &source.blocks[b_idx];
            for parameter in &block.parameters {
                if let Some(carrier) = carrier_range(parameter.scalar_type) {
                    value_entries.push(ValueSlotEntry::new(parameter.value, carrier));
                }
            }
            let mut access = relations::CheckedAccess::default();
            let instructions = &block.instructions;
            for (position, inst) in instructions.iter().enumerate() {
                if !sealed_orders.is_empty()
                    && let Some(decision) = access.observe(
                        source.machine,
                        sealed_orders,
                        instructions.slice(0..position),
                        inst,
                    )
                {
                    analysis.sealed_comparisons.push(decision);
                }
                let Some(result) = inst.result else {
                    continue;
                };
                if let Some(carrier) = carrier_range(result.scalar_type) {
                    value_entries.push(ValueSlotEntry::new(result.value, carrier));
                }
                if result.scalar_type
                    != ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                {
                    continue;
                }
                match *inst.kind() {
                    LegalizedScalarInstructionKind::Compare {
                        predicate,
                        operand_type,
                        right_operand_type,
                        left,
                        right,
                    } if is_ranged_scalar(operand_type) && is_ranged_scalar(right_operand_type) => {
                        if let Some(guard) = boolean_guards.get(inst) {
                            cond_defs.push((result.value, ConditionDef::BooleanEquality(guard)));
                            continue;
                        }
                        cond_defs.push((
                            result.value,
                            ConditionDef::Compare {
                                block: b_u32,
                                predicate,
                                left,
                                right,
                            },
                        ));
                    }
                    LegalizedScalarInstructionKind::BooleanNot { operand } => {
                        cond_defs.push((result.value, ConditionDef::Not(operand)));
                    }
                    LegalizedScalarInstructionKind::BitwiseAnd { left, right } => {
                        cond_defs.push((result.value, ConditionDef::And(left, right)));
                    }
                    LegalizedScalarInstructionKind::BitwiseOr { left, right } => {
                        cond_defs.push((result.value, ConditionDef::Or(left, right)));
                    }
                    LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                    | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                    | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::MachineAddress { .. }
                    | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. }
                    | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                    | LegalizedScalarInstructionKind::AtomicAccess { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                    | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                    | LegalizedScalarInstructionKind::EstablishCase { .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                    | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                    | LegalizedScalarInstructionKind::BorrowAt { .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                    | LegalizedScalarInstructionKind::EstablishReference { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                    | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                    | LegalizedScalarInstructionKind::EstablishElementView { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. }
                    | LegalizedScalarInstructionKind::Constant(_)
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
            }
            if let LegalizedScalarTerminator::StructuralCase { cases, .. } = &block.terminator {
                for case in cases.iter() {
                    for payload in case.payloads.iter() {
                        if let Some(carrier) = carrier_range(payload.parameter.scalar_type) {
                            value_entries
                                .push(ValueSlotEntry::new(payload.parameter.value, carrier));
                        }
                    }
                }
            }
        }
        if !cond_defs.is_sorted_by_key(|(id, _)| *id) {
            cond_defs.sort_unstable_by_key(|(id, _)| *id);
        }
        if !analysis
            .sealed_comparisons
            .is_sorted_by_key(|entry| entry.0)
        {
            analysis
                .sealed_comparisons
                .sort_unstable_by_key(|entry| entry.0);
        }
        if !value_entries.is_sorted_by_key(|entry| entry.value) {
            value_entries.sort_unstable_by_key(|entry| entry.value);
        }
        value_entries.dedup_by_key(|entry| entry.value);
        if value_entries.len() >= u32::MAX as usize {
            return Self::default();
        }
        let value_slots = ValueSlotTable::new(value_entries);

        // Seed entry parameters from Stage 03 `MachineValueRanges` intersected with carrier.
        for parameter in &source.parameters {
            if let Some(slot) = value_slots.slot_of(value_entries, parameter.value) {
                let carrier = value_entries[slot].carrier;
                let seeded = machine_ranges
                    .and_then(|ranges| ranges.parameter(parameter.value))
                    .and_then(|proved| carrier.intersect(proved))
                    .unwrap_or(carrier);
                value_entries[slot].def = Some(seeded);
            }
        }
        if let Some(ranges) = machine_ranges {
            for &(value, range) in &ranges.parameters {
                if let Some(slot) = value_slots.slot_of(value_entries, value)
                    && value_entries[slot].def.is_none()
                {
                    value_entries[slot].def = Some(range);
                }
            }
        }
        // Entry block parameters (if any) and StructuralCase payloads start at carrier.
        for parameter in &source.blocks[entry_idx].parameters {
            if let Some(slot) = value_slots.slot_of(value_entries, parameter.value) {
                value_entries[slot].def = Some(value_entries[slot].carrier);
            }
        }
        for &b_u32 in rpo.iter() {
            if let LegalizedScalarTerminator::StructuralCase { cases, .. } =
                &source.blocks[b_u32 as usize].terminator
            {
                for case in cases.iter() {
                    for payload in case.payloads.iter() {
                        if let Some(slot) =
                            value_slots.slot_of(value_entries, payload.parameter.value)
                        {
                            value_entries[slot].def = Some(value_entries[slot].carrier);
                        }
                    }
                }
            }
        }

        // Fast path for single-block acyclic functions: no CFG edges, no joins,
        // no branch refinements, and no `op_blocks` table needed.
        if rpo.len() == 1 && !any_loop_header {
            let order_decisions = relations::ComparisonFacts {
                machine: source.machine,
                contracts: all_proved_ranges,
                guards: &GuardComparisons::default(),
                incoming_offsets: &[],
                incoming_edges: &[],
                outgoing_edges: &[],
                edge_bindings: &[],
                loop_headers: is_loop_header,
                entry: entry_u32,
            }
            .decisions(&analysis, cond_defs);
            for inst in source.blocks[entry_idx].instructions.iter() {
                transfer_instruction(
                    inst,
                    &[],
                    &value_slots,
                    value_entries,
                    all_proved_ranges,
                    &order_decisions,
                );
            }
            let def_ranges = value_entries
                .iter()
                .filter_map(|entry| entry.def.map(|range| (entry.value, range)))
                .collect();
            return Self {
                boolean_guards,
                def_ranges,
                block_refinement_offsets: Vec::new(),
                block_refinement_entries: Vec::new(),
                op_blocks: Vec::new(),
                ..analysis
            };
        }

        // Build flat CSR outgoing/incoming edge tables and flat edge bindings.
        let mut guards = GuardComparisons::default();
        outgoing_offsets.reset();
        outgoing_offsets.push(0);
        outgoing_edges.clear();
        edge_bindings.clear();
        let incoming_offsets = incoming_offsets.zeroed(num_blocks + 1);
        let mut any_edge_guard = false;

        for (b_idx, block) in source.blocks.iter().enumerate() {
            if dfs_state[b_idx] != 0 {
                match &block.terminator {
                    LegalizedScalarTerminator::Jump { successor, .. } => {
                        if let Some(target) = source.block_index(successor.target) {
                            let Ok(binding_start) = u32::try_from(edge_bindings.len()) else {
                                return Self::default();
                            };
                            for binding in &successor.bindings {
                                edge_bindings.push((binding.parameter, binding.argument));
                            }
                            let Ok(binding_end) = u32::try_from(edge_bindings.len()) else {
                                return Self::default();
                            };
                            outgoing_edges.push(OutgoingEdge {
                                target: target as u32,
                                binding_start,
                                binding_end,
                                guard: EdgeGuard::default(),
                            });
                            let Some(next_in) = incoming_offsets[target + 1].checked_add(1) else {
                                return Self::default();
                            };
                            incoming_offsets[target + 1] = next_in;
                        }
                    }
                    LegalizedScalarTerminator::Conditional {
                        condition,
                        when_true,
                        when_false,
                        ..
                    } => {
                        for (succ, expected) in [(when_true, true), (when_false, false)] {
                            if let Some(target) = source.block_index(succ.target) {
                                let Ok(binding_start) = u32::try_from(edge_bindings.len()) else {
                                    return Self::default();
                                };
                                for binding in &succ.bindings {
                                    edge_bindings.push((binding.parameter, binding.argument));
                                }
                                let Ok(binding_end) = u32::try_from(edge_bindings.len()) else {
                                    return Self::default();
                                };
                                let guard = guards.record(*condition, expected, &cond_defs);
                                if !guards.outcomes(&guard).is_empty()
                                    || !guards.get(&guard).is_empty()
                                {
                                    any_edge_guard = true;
                                }
                                outgoing_edges.push(OutgoingEdge {
                                    target: target as u32,
                                    binding_start,
                                    binding_end,
                                    guard,
                                });
                                let Some(next_in) = incoming_offsets[target + 1].checked_add(1)
                                else {
                                    return Self::default();
                                };
                                incoming_offsets[target + 1] = next_in;
                            }
                        }
                    }
                    LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                        for case in cases.iter() {
                            if let Some(target) = source.block_index(case.target) {
                                let Ok(binding_start) = u32::try_from(edge_bindings.len()) else {
                                    return Self::default();
                                };
                                outgoing_edges.push(OutgoingEdge {
                                    target: target as u32,
                                    binding_start,
                                    binding_end: binding_start,
                                    guard: EdgeGuard::default(),
                                });
                                let Some(next_in) = incoming_offsets[target + 1].checked_add(1)
                                else {
                                    return Self::default();
                                };
                                incoming_offsets[target + 1] = next_in;
                            }
                        }
                    }
                    LegalizedScalarTerminator::EliminateEmpty { .. }
                    | LegalizedScalarTerminator::InvokeNoNormal { .. }
                    | LegalizedScalarTerminator::ExternalCompletion { .. }
                    | LegalizedScalarTerminator::Crash { .. }
                    | LegalizedScalarTerminator::PrivilegeExit { .. }
                    | LegalizedScalarTerminator::Return(_)
                    | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
                }
            }
            let Ok(edge_offset) = u32::try_from(outgoing_edges.len()) else {
                return Self::default();
            };
            outgoing_offsets.push(edge_offset);
        }

        let total_edges = outgoing_edges.len();
        for block_pos in 0..num_blocks {
            let Some(sum) =
                incoming_offsets[block_pos + 1].checked_add(incoming_offsets[block_pos])
            else {
                return Self::default();
            };
            incoming_offsets[block_pos + 1] = sum;
        }
        // Scatter incoming edges `(pred_block, flat_edge_index)` in RPO predecessor order
        // using `incoming_offsets[target_idx]` as write cursors, then shift right to restore bounds.
        let mut incoming_edges: Vec<(u32, u32)> = vec![(0, 0); total_edges];
        for &b_u32 in rpo.iter() {
            let b_idx = b_u32 as usize;
            let edge_start = outgoing_offsets[b_idx] as usize;
            let edge_end = outgoing_offsets[b_idx + 1] as usize;
            for (offset, edge) in outgoing_edges[edge_start..edge_end].iter().enumerate() {
                let flat_edge = (edge_start + offset) as u32;
                let target_index = edge.target as usize;
                let slot = incoming_offsets[target_index];
                incoming_edges[slot as usize] = (b_u32, flat_edge);
                incoming_offsets[target_index] = slot + 1;
            }
        }
        incoming_offsets.copy_within(0..num_blocks, 1);
        incoming_offsets[0] = 0;

        let order_decisions = relations::ComparisonFacts {
            machine: source.machine,
            contracts: all_proved_ranges,
            guards: &guards,
            incoming_offsets,
            incoming_edges: &incoming_edges,
            outgoing_edges,
            edge_bindings,
            loop_headers: is_loop_header,
            entry: entry_u32,
        }
        .decisions(&analysis, cond_defs);

        let mut edge_refinements: Vec<InlineRefinements> = if any_edge_guard {
            vec![InlineRefinements::Empty; total_edges]
        } else {
            Vec::new()
        };
        edge_binding_ranges.clear();
        edge_binding_ranges.resize(edge_bindings.len(), None);

        let mut block_refinements: Vec<InlineRefinements> = if any_edge_guard {
            vec![InlineRefinements::Empty; num_blocks]
        } else {
            Vec::new()
        };
        let visited_block = visited_block.zeroed(num_blocks);
        refined_scratch.clear();
        next_refinements_scratch.clear();

        // Phase 1: Forward fixpoint with widening on loop headers.
        // On an acyclic reachable CFG (`!any_loop_header`), RPO is a topological
        // order so iteration 0 visits every reachable predecessor before each
        // block and reaches the exact least fixpoint in a single pass.
        // When loops are present, track value-slot user blocks (flat CSR) and
        // an RPO-ordered two-pass dirty-block worklist so iterations >= 1 and
        // Phase-2 narrowing only revisit blocks affected by changed values or
        // changed incoming edges.
        let mut converged = false;
        let mut rpo_position: Vec<u32> = Vec::new();
        let mut slot_user_blocks = SlotUserBlocks::default();
        let mut worklist = RpoPassWorklist::default();
        let mut touched_after_init: Vec<bool> = Vec::new();
        let mut changed_slots: Vec<u32> = Vec::new();
        let mut changed_targets: Vec<u32> = Vec::new();

        if !any_loop_header {
            for &b_u32 in rpo.iter() {
                let b_idx = b_u32 as usize;
                let block = &source.blocks[b_idx];
                if b_idx != entry_idx {
                    let incoming_slice = &incoming_edges
                        [incoming_offsets[b_idx] as usize..incoming_offsets[b_idx + 1] as usize];
                    let current_refinements = if any_edge_guard {
                        Some(&mut block_refinements[b_idx])
                    } else {
                        None
                    };
                    join_block_entry(
                        block,
                        RangeJoinState {
                            incoming: incoming_slice,
                            outgoing_edges,
                            edge_bindings,
                            visited_block,
                            edge_refinements: &edge_refinements,
                            edge_binding_ranges,
                            value_slots: &value_slots,
                        },
                        value_entries,
                        current_refinements,
                        next_refinements_scratch,
                        JoinMode::Standard,
                        None,
                    );
                }

                let block_ref_slice: &[(ValueId, ValueRange)] = if any_edge_guard {
                    block_refinements[b_idx].as_slice()
                } else {
                    &[]
                };
                for inst in block.instructions.iter() {
                    transfer_instruction(
                        inst,
                        block_ref_slice,
                        &value_slots,
                        value_entries,
                        all_proved_ranges,
                        &order_decisions,
                    );
                }

                let edge_start = outgoing_offsets[b_idx] as usize;
                let edge_end = outgoing_offsets[b_idx + 1] as usize;
                if (any_edge_guard || !edge_bindings.is_empty()) && edge_start < edge_end {
                    update_outgoing_edges(
                        OutgoingEdgeInputs {
                            outgoing: &outgoing_edges[edge_start..edge_end],
                            edge_bindings,
                            block_refinements: block_ref_slice,
                            guards: &guards,
                            value_slots: &value_slots,
                            value_entries,
                        },
                        if any_edge_guard {
                            &mut edge_refinements[edge_start..edge_end]
                        } else {
                            &mut []
                        },
                        edge_binding_ranges,
                        refined_scratch,
                        None,
                    );
                }

                visited_block[b_idx] = true;
            }
            converged = true;
        } else {
            rpo_position = vec![u32::MAX; num_blocks];
            for (rpo_index, &block_u32) in rpo.iter().enumerate() {
                rpo_position[block_u32 as usize] = rpo_index as u32;
            }
            slot_user_blocks = SlotUserBlocks::build(
                source,
                rpo,
                RangeEdgeGraph {
                    outgoing_offsets,
                    outgoing_edges,
                    edge_bindings,
                    guards: &guards,
                },
                &value_slots,
                value_entries,
            );
            worklist = RpoPassWorklist::new(rpo.len());
            touched_after_init = is_loop_header.to_vec();

            // Iteration 0: full RPO sweep; schedule back-edge / earlier-RPO
            // dependents into `next_pass` for iteration 1.
            for (cur_rpo_pos, &b_u32) in rpo.iter().enumerate() {
                let cur_rpo_u32 = cur_rpo_pos as u32;
                let b_idx = b_u32 as usize;
                changed_slots.clear();
                changed_targets.clear();
                let block = &source.blocks[b_idx];
                if b_idx != entry_idx {
                    let incoming_slice = &incoming_edges
                        [incoming_offsets[b_idx] as usize..incoming_offsets[b_idx + 1] as usize];
                    let current_refinements = if any_edge_guard {
                        Some(&mut block_refinements[b_idx])
                    } else {
                        None
                    };
                    join_block_entry(
                        block,
                        RangeJoinState {
                            incoming: incoming_slice,
                            outgoing_edges,
                            edge_bindings,
                            visited_block,
                            edge_refinements: &edge_refinements,
                            edge_binding_ranges,
                            value_slots: &value_slots,
                        },
                        value_entries,
                        current_refinements,
                        next_refinements_scratch,
                        JoinMode::Standard,
                        Some(&mut changed_slots),
                    );
                }

                let block_ref_slice: &[(ValueId, ValueRange)] = if any_edge_guard {
                    block_refinements[b_idx].as_slice()
                } else {
                    &[]
                };
                for inst in block.instructions.iter() {
                    if let Some(updated_slot) = transfer_instruction(
                        inst,
                        block_ref_slice,
                        &value_slots,
                        value_entries,
                        all_proved_ranges,
                        &order_decisions,
                    ) {
                        changed_slots.push(updated_slot as u32);
                    }
                }

                let edge_start = outgoing_offsets[b_idx] as usize;
                let edge_end = outgoing_offsets[b_idx + 1] as usize;
                if (any_edge_guard || !edge_bindings.is_empty()) && edge_start < edge_end {
                    update_outgoing_edges(
                        OutgoingEdgeInputs {
                            outgoing: &outgoing_edges[edge_start..edge_end],
                            edge_bindings,
                            block_refinements: block_ref_slice,
                            guards: &guards,
                            value_slots: &value_slots,
                            value_entries,
                        },
                        if any_edge_guard {
                            &mut edge_refinements[edge_start..edge_end]
                        } else {
                            &mut []
                        },
                        edge_binding_ranges,
                        refined_scratch,
                        Some(&mut changed_targets),
                    );
                }

                visited_block[b_idx] = true;
                for &slot in &changed_slots {
                    for &user_block in slot_user_blocks.blocks_for(slot as usize) {
                        if user_block != b_u32 {
                            worklist.schedule_block(user_block, cur_rpo_u32, &rpo_position, false);
                        }
                    }
                }
                for edge in &outgoing_edges[edge_start..edge_end] {
                    worklist.schedule_block(edge.target, cur_rpo_u32, &rpo_position, false);
                }
            }

            if !worklist.has_next_pass() {
                converged = true;
            } else {
                for _iter in 1..MAX_WIDEN_ITERS {
                    worklist.advance_pass();
                    while let Some(cur_rpo_u32) = worklist.pop_current() {
                        let b_u32 = rpo[cur_rpo_u32 as usize];
                        let b_idx = b_u32 as usize;
                        touched_after_init[b_idx] = true;
                        changed_slots.clear();
                        changed_targets.clear();
                        let block = &source.blocks[b_idx];
                        if b_idx != entry_idx {
                            let widen_here = is_loop_header[b_idx];
                            let incoming_slice = &incoming_edges[incoming_offsets[b_idx] as usize
                                ..incoming_offsets[b_idx + 1] as usize];
                            let current_refinements = if any_edge_guard {
                                Some(&mut block_refinements[b_idx])
                            } else {
                                None
                            };
                            join_block_entry(
                                block,
                                RangeJoinState {
                                    incoming: incoming_slice,
                                    outgoing_edges,
                                    edge_bindings,
                                    visited_block,
                                    edge_refinements: &edge_refinements,
                                    edge_binding_ranges,
                                    value_slots: &value_slots,
                                },
                                value_entries,
                                current_refinements,
                                next_refinements_scratch,
                                if widen_here {
                                    JoinMode::Widen
                                } else {
                                    JoinMode::Standard
                                },
                                Some(&mut changed_slots),
                            );
                        }

                        let block_ref_slice: &[(ValueId, ValueRange)] = if any_edge_guard {
                            block_refinements[b_idx].as_slice()
                        } else {
                            &[]
                        };
                        for inst in block.instructions.iter() {
                            if let Some(updated_slot) = transfer_instruction(
                                inst,
                                block_ref_slice,
                                &value_slots,
                                value_entries,
                                all_proved_ranges,
                                &order_decisions,
                            ) {
                                changed_slots.push(updated_slot as u32);
                            }
                        }

                        let edge_start = outgoing_offsets[b_idx] as usize;
                        let edge_end = outgoing_offsets[b_idx + 1] as usize;
                        if (any_edge_guard || !edge_bindings.is_empty()) && edge_start < edge_end {
                            update_outgoing_edges(
                                OutgoingEdgeInputs {
                                    outgoing: &outgoing_edges[edge_start..edge_end],
                                    edge_bindings,
                                    block_refinements: block_ref_slice,
                                    guards: &guards,
                                    value_slots: &value_slots,
                                    value_entries,
                                },
                                if any_edge_guard {
                                    &mut edge_refinements[edge_start..edge_end]
                                } else {
                                    &mut []
                                },
                                edge_binding_ranges,
                                refined_scratch,
                                Some(&mut changed_targets),
                            );
                        }

                        for &slot in &changed_slots {
                            for &user_block in slot_user_blocks.blocks_for(slot as usize) {
                                if user_block != b_u32 {
                                    worklist.schedule_block(
                                        user_block,
                                        cur_rpo_u32,
                                        &rpo_position,
                                        true,
                                    );
                                }
                            }
                        }
                        for &target_block in &changed_targets {
                            worklist.schedule_block(target_block, cur_rpo_u32, &rpo_position, true);
                        }
                    }
                    if !worklist.has_next_pass() {
                        converged = true;
                        break;
                    }
                }
            }
        }

        // Defensive fallback if an unusual CFG did not reach fixpoint in
        // `MAX_WIDEN_ITERS`: widen all loop-header parameters to full carrier
        // and clear loop-header refinements, then do one final sound pass.
        if !converged {
            for &b_u32 in rpo.iter() {
                let b_idx = b_u32 as usize;
                if is_loop_header[b_idx] {
                    if any_edge_guard {
                        block_refinements[b_idx].clear();
                    }
                    for parameter in &source.blocks[b_idx].parameters {
                        if let Some(slot) = value_slots.slot_of(value_entries, parameter.value) {
                            value_entries[slot].def = Some(value_entries[slot].carrier);
                        }
                    }
                }
            }
            for &b_u32 in rpo.iter() {
                let b_idx = b_u32 as usize;
                let block = &source.blocks[b_idx];
                if b_idx != entry_idx && !is_loop_header[b_idx] {
                    let incoming_slice = &incoming_edges
                        [incoming_offsets[b_idx] as usize..incoming_offsets[b_idx + 1] as usize];
                    let current_refinements = if any_edge_guard {
                        Some(&mut block_refinements[b_idx])
                    } else {
                        None
                    };
                    join_block_entry(
                        block,
                        RangeJoinState {
                            incoming: incoming_slice,
                            outgoing_edges,
                            edge_bindings,
                            visited_block,
                            edge_refinements: &edge_refinements,
                            edge_binding_ranges,
                            value_slots: &value_slots,
                        },
                        value_entries,
                        current_refinements,
                        next_refinements_scratch,
                        JoinMode::Standard,
                        None,
                    );
                }
                let block_ref_slice: &[(ValueId, ValueRange)] = if any_edge_guard {
                    block_refinements[b_idx].as_slice()
                } else {
                    &[]
                };
                for inst in block.instructions.iter() {
                    transfer_instruction(
                        inst,
                        block_ref_slice,
                        &value_slots,
                        value_entries,
                        all_proved_ranges,
                        &order_decisions,
                    );
                }
                // Widening invalidates every outgoing fact that depended on a
                // narrower header parameter. Publish the refreshed bindings
                // before later blocks in reverse postorder consume them.
                let edge_start = outgoing_offsets[b_idx] as usize;
                let edge_end = outgoing_offsets[b_idx + 1] as usize;
                if (any_edge_guard || !edge_bindings.is_empty()) && edge_start < edge_end {
                    update_outgoing_edges(
                        OutgoingEdgeInputs {
                            outgoing: &outgoing_edges[edge_start..edge_end],
                            edge_bindings,
                            block_refinements: block_ref_slice,
                            guards: &guards,
                            value_slots: &value_slots,
                            value_entries,
                        },
                        if any_edge_guard {
                            &mut edge_refinements[edge_start..edge_end]
                        } else {
                            &mut []
                        },
                        edge_binding_ranges,
                        refined_scratch,
                        None,
                    );
                }
            }
        } else if any_loop_header {
            // Phase 2: Bounded narrowing pass (only tightens within the
            // converged post-fixpoint, recovering exact upper bounds like
            // `i in [0, 64]` at loop headers from `i < 64` + `i + 1`).
            // Seed only blocks touched during widening iterations (including
            // all loop headers); blocks untouched after pass 0 already hold
            // their exact fixed point.
            for (rpo_index, &b_u32) in rpo.iter().enumerate() {
                if touched_after_init[b_u32 as usize] {
                    worklist.enqueue_next(rpo_index as u32);
                }
            }
            for _ in 0..MAX_NARROW_ITERS {
                if !worklist.advance_pass() {
                    break;
                }
                while let Some(cur_rpo_u32) = worklist.pop_current() {
                    let b_u32 = rpo[cur_rpo_u32 as usize];
                    let b_idx = b_u32 as usize;
                    changed_slots.clear();
                    changed_targets.clear();
                    let block = &source.blocks[b_idx];
                    if b_idx != entry_idx {
                        let incoming_slice = &incoming_edges[incoming_offsets[b_idx] as usize
                            ..incoming_offsets[b_idx + 1] as usize];
                        let current_refinements = if any_edge_guard {
                            Some(&mut block_refinements[b_idx])
                        } else {
                            None
                        };
                        join_block_entry(
                            block,
                            RangeJoinState {
                                incoming: incoming_slice,
                                outgoing_edges,
                                edge_bindings,
                                visited_block,
                                edge_refinements: &edge_refinements,
                                edge_binding_ranges,
                                value_slots: &value_slots,
                            },
                            value_entries,
                            current_refinements,
                            next_refinements_scratch,
                            JoinMode::Narrow,
                            Some(&mut changed_slots),
                        );
                    }
                    let block_ref_slice: &[(ValueId, ValueRange)] = if any_edge_guard {
                        block_refinements[b_idx].as_slice()
                    } else {
                        &[]
                    };
                    for inst in block.instructions.iter() {
                        if let Some(updated_slot) = transfer_instruction(
                            inst,
                            block_ref_slice,
                            &value_slots,
                            value_entries,
                            all_proved_ranges,
                            &order_decisions,
                        ) {
                            changed_slots.push(updated_slot as u32);
                        }
                    }
                    let edge_start = outgoing_offsets[b_idx] as usize;
                    let edge_end = outgoing_offsets[b_idx + 1] as usize;
                    if (any_edge_guard || !edge_bindings.is_empty()) && edge_start < edge_end {
                        update_outgoing_edges(
                            OutgoingEdgeInputs {
                                outgoing: &outgoing_edges[edge_start..edge_end],
                                edge_bindings,
                                block_refinements: block_ref_slice,
                                guards: &guards,
                                value_slots: &value_slots,
                                value_entries,
                            },
                            if any_edge_guard {
                                &mut edge_refinements[edge_start..edge_end]
                            } else {
                                &mut []
                            },
                            edge_binding_ranges,
                            refined_scratch,
                            Some(&mut changed_targets),
                        );
                    }
                    for &slot in &changed_slots {
                        for &user_block in slot_user_blocks.blocks_for(slot as usize) {
                            if user_block != b_u32 {
                                worklist.schedule_block(
                                    user_block,
                                    cur_rpo_u32,
                                    &rpo_position,
                                    true,
                                );
                            }
                        }
                    }
                    for &target_block in &changed_targets {
                        worklist.schedule_block(target_block, cur_rpo_u32, &rpo_position, true);
                    }
                }
            }
        }

        // Pack surviving per-block refinements into flat CSR arrays and only
        // record `op_blocks` for reachable blocks that carry non-empty refinements.
        let mut total_refinement_entries = 0usize;
        let mut refined_op_count = 0usize;
        if any_edge_guard {
            for (b_idx, &state) in dfs_state.iter().enumerate() {
                if state == 0 {
                    block_refinements[b_idx].clear();
                } else if !block_refinements[b_idx].is_empty() {
                    if any_loop_header {
                        refined_scratch.clear();
                        for &(value_id, range) in block_refinements[b_idx].as_slice() {
                            if lookup_def(&value_slots, value_entries, value_id)
                                .is_none_or(|base| range.min > base.min || range.max < base.max)
                            {
                                refined_scratch.push((value_id, range));
                            }
                        }
                        block_refinements[b_idx].replace_from_slice(refined_scratch);
                    }
                    if !block_refinements[b_idx].is_empty() {
                        total_refinement_entries += block_refinements[b_idx].len();
                        refined_op_count += source.blocks[b_idx].instructions.len();
                    }
                }
            }
        }
        let (block_refinement_offsets, block_refinement_entries, op_blocks) =
            if total_refinement_entries > 0 && total_refinement_entries <= u32::MAX as usize {
                let mut refinement_offsets: Vec<u32> = Vec::with_capacity(num_blocks + 1);
                let mut refinement_entries = Vec::with_capacity(total_refinement_entries);
                let mut op_blocks: Vec<(OperationId, u32)> = Vec::with_capacity(refined_op_count);
                refinement_offsets.push(0);
                for (block_index, block) in source.blocks.iter().enumerate() {
                    let entries = block_refinements[block_index].as_slice();
                    if !entries.is_empty() {
                        refinement_entries.extend_from_slice(entries);
                        let block_u32 = block_index as u32;
                        for inst in block.instructions.iter() {
                            op_blocks.push((inst.operation, block_u32));
                        }
                    }
                    refinement_offsets.push(refinement_entries.len() as u32);
                }
                if op_blocks.len() > 1
                    && !op_blocks.is_sorted_by_key(|(operation_id, _)| *operation_id)
                {
                    op_blocks.sort_unstable_by_key(|(operation_id, _)| *operation_id);
                }
                (refinement_offsets, refinement_entries, op_blocks)
            } else {
                (Vec::new(), Vec::new(), Vec::new())
            };

        let def_ranges = value_entries
            .iter()
            .filter_map(|entry| entry.def.map(|range| (entry.value, range)))
            .collect();

        Self {
            boolean_guards,
            def_ranges,
            block_refinement_offsets,
            block_refinement_entries,
            op_blocks,
            ..analysis
        }
    }

    fn range_at_block(&self, block_index: usize, value: ValueId) -> Option<ValueRange> {
        if block_index + 1 < self.block_refinement_offsets.len() {
            let start = self.block_refinement_offsets[block_index] as usize;
            let end = self.block_refinement_offsets[block_index + 1] as usize;
            let refined = &self.block_refinement_entries[start..end];
            if !refined.is_empty()
                && let Ok(entry_index) = refined.binary_search_by_key(&value, |(id, _)| *id)
            {
                return Some(refined[entry_index].1);
            }
        }
        self.def_range(value)
    }

    fn range_at_operation(&self, operation: OperationId, value: ValueId) -> Option<ValueRange> {
        if !self.op_blocks.is_empty()
            && let Ok(index) = self
                .op_blocks
                .binary_search_by_key(&operation, |(candidate, _)| *candidate)
        {
            return self.range_at_block(self.op_blocks[index].1 as usize, value);
        }
        self.def_range(value)
    }

    pub(crate) fn def_range(&self, value: ValueId) -> Option<ValueRange> {
        self.def_ranges
            .binary_search_by_key(&value, |(id, _)| *id)
            .ok()
            .map(|entry_index| self.def_ranges[entry_index].1)
    }

    pub(crate) fn has_block_refinements(&self) -> bool {
        !self.block_refinement_entries.is_empty()
    }

    pub(crate) fn block_refinements(&self, block_index: usize) -> &[(ValueId, ValueRange)] {
        if block_index + 1 < self.block_refinement_offsets.len() {
            let start = self.block_refinement_offsets[block_index] as usize;
            let end = self.block_refinement_offsets[block_index + 1] as usize;
            &self.block_refinement_entries[start..end]
        } else {
            &[]
        }
    }
}

fn is_ranged_scalar(value_type: ClosedScalarType) -> bool {
    value_type == ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        || fixed_integer_word(value_type).is_some()
}

fn carrier_range(value_type: ClosedScalarType) -> Option<ValueRange> {
    if !is_ranged_scalar(value_type) {
        return None;
    }
    ValueRange::from_scalar_type(value_type.as_checking())
}

#[derive(Clone, Copy)]
struct ValueSlotEntry {
    value: ValueId,
    carrier: ValueRange,
    def: Option<ValueRange>,
}

impl ValueSlotEntry {
    #[inline]
    fn new(value: ValueId, carrier: ValueRange) -> Self {
        Self {
            value,
            carrier,
            def: None,
        }
    }
}

struct ValueSlotTable {
    slots: ValueSlots,
}

impl ValueSlotTable {
    fn new(entries: &[ValueSlotEntry]) -> Self {
        Self {
            slots: ValueSlots::new(entries, |entry| entry.value),
        }
    }

    #[inline]
    fn slot_of(&self, entries: &[ValueSlotEntry], value: ValueId) -> Option<usize> {
        self.slots.lookup(value, entries, |entry| entry.value)
    }
}

fn lookup_def(
    value_slots: &ValueSlotTable,
    entries: &[ValueSlotEntry],
    value: ValueId,
) -> Option<ValueRange> {
    value_slots
        .slot_of(entries, value)
        .and_then(|slot| entries[slot].def)
}

fn lookup_effective(
    value: ValueId,
    refinements: &[(ValueId, ValueRange)],
    value_slots: &ValueSlotTable,
    entries: &[ValueSlotEntry],
) -> Option<ValueRange> {
    if !refinements.is_empty()
        && let Ok(entry_index) = refinements.binary_search_by_key(&value, |(id, _)| *id)
    {
        return Some(refinements[entry_index].1);
    }
    lookup_def(value_slots, entries, value)
}

#[derive(Clone, Default)]
enum InlineRefinements {
    #[default]
    Empty,
    One((ValueId, ValueRange)),
    Two([(ValueId, ValueRange); 2]),
    // Keeping the rarely-spilled Vec behind an Arc preserves compact enum layout for 0/1/2-entry edges.
    Spill(std::sync::Arc<Vec<(ValueId, ValueRange)>>),
}

impl InlineRefinements {
    fn as_slice(&self) -> &[(ValueId, ValueRange)] {
        match self {
            Self::Empty => &[],
            Self::One(entry) => std::slice::from_ref(entry),
            Self::Two(entries) => entries.as_slice(),
            Self::Spill(entries) => entries.as_slice(),
        }
    }

    fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    fn len(&self) -> usize {
        self.as_slice().len()
    }

    fn clear(&mut self) {
        if let Self::Spill(entries) = self {
            std::sync::Arc::make_mut(entries).clear();
        } else {
            *self = Self::Empty;
        }
    }

    fn replace_from_slice(&mut self, next: &[(ValueId, ValueRange)]) -> bool {
        if self.as_slice() == next {
            return false;
        }
        match next {
            [] => self.clear(),
            &[first] => {
                if let Self::Spill(entries) = self {
                    let entries = std::sync::Arc::make_mut(entries);
                    entries.clear();
                    entries.push(first);
                } else {
                    *self = Self::One(first);
                }
            }
            &[first, second] => {
                if let Self::Spill(entries) = self {
                    let entries = std::sync::Arc::make_mut(entries);
                    entries.clear();
                    entries.extend_from_slice(&[first, second]);
                } else {
                    *self = Self::Two([first, second]);
                }
            }
            _ => match self {
                Self::Spill(entries) => {
                    let entries = std::sync::Arc::make_mut(entries);
                    entries.clear();
                    entries.extend_from_slice(next);
                }
                Self::Empty | Self::One(_) | Self::Two(_) => {
                    *self = Self::Spill(std::sync::Arc::new(next.to_vec()))
                }
            },
        }
        true
    }
}

// Single flat CSR buffer: `data[0..=slot_count]` stores absolute start/end
// indices into `data`, and `data[slot_count + 1..]` stores deduplicated reader
// block indices per value slot.
#[derive(Default)]
struct SlotUserBlocks {
    data: Vec<u32>,
    slot_count: usize,
}

#[derive(Clone, Copy)]
struct RangeEdgeGraph<'a> {
    outgoing_offsets: &'a [u32],
    outgoing_edges: &'a [OutgoingEdge],
    edge_bindings: &'a [(ValueId, ValueId)],
    guards: &'a GuardComparisons,
}

impl SlotUserBlocks {
    fn build(
        source: &legalized_operations::native_geometry::NativeBody<'_>,
        rpo: &[u32],
        graph: RangeEdgeGraph<'_>,
        value_slots: &ValueSlotTable,
        value_entries: &[ValueSlotEntry],
    ) -> Self {
        let RangeEdgeGraph {
            outgoing_offsets,
            outgoing_edges,
            edge_bindings,
            guards,
        } = graph;
        let slot_count = value_entries.len();
        if slot_count == 0 {
            return Self::default();
        }
        let Some(header_len) = slot_count.checked_add(1) else {
            return Self::default();
        };
        let Ok(header_len_u32) = u32::try_from(header_len) else {
            return Self::default();
        };
        let mut data = vec![0u32; header_len];
        let mut last_seen_block = vec![u32::MAX; slot_count];
        for &block_u32 in rpo {
            let mut record_read = |value: ValueId| {
                if let Some(slot) = value_slots.slot_of(value_entries, value)
                    && last_seen_block[slot] != block_u32
                {
                    last_seen_block[slot] = block_u32;
                    data[slot + 1] += 1;
                }
            };
            visit_block_value_reads(
                source,
                block_u32 as usize,
                outgoing_offsets,
                outgoing_edges,
                edge_bindings,
                guards,
                &mut record_read,
            );
        }

        data[0] = header_len_u32;
        for slot in 0..slot_count {
            let Some(next) = data[slot + 1].checked_add(data[slot]) else {
                return Self::default();
            };
            data[slot + 1] = next;
        }
        let total = data[slot_count] as usize;
        data.resize(total, 0u32);

        last_seen_block.fill(u32::MAX);
        for &block_u32 in rpo {
            let mut record_read = |value: ValueId| {
                if let Some(slot) = value_slots.slot_of(value_entries, value)
                    && last_seen_block[slot] != block_u32
                {
                    last_seen_block[slot] = block_u32;
                    let position = data[slot];
                    data[position as usize] = block_u32;
                    data[slot] = position + 1;
                }
            };
            visit_block_value_reads(
                source,
                block_u32 as usize,
                outgoing_offsets,
                outgoing_edges,
                edge_bindings,
                guards,
                &mut record_read,
            );
        }
        data.copy_within(0..slot_count, 1);
        data[0] = header_len_u32;

        Self { data, slot_count }
    }

    fn blocks_for(&self, slot: usize) -> &[u32] {
        if slot >= self.slot_count {
            return &[];
        }
        let start = self.data[slot] as usize;
        let end = self.data[slot + 1] as usize;
        &self.data[start..end]
    }
}

fn visit_block_value_reads(
    source: &legalized_operations::native_geometry::NativeBody<'_>,
    block_index: usize,
    outgoing_offsets: &[u32],
    outgoing_edges: &[OutgoingEdge],
    edge_bindings: &[(ValueId, ValueId)],
    guards: &GuardComparisons,
    on_value: &mut impl FnMut(ValueId),
) {
    for instruction in source.blocks[block_index].instructions.iter() {
        if instruction.result.is_none() {
            continue;
        }
        match &*instruction.kind() {
            LegalizedScalarInstructionKind::IntegerWiden { operand, .. }
            | LegalizedScalarInstructionKind::IntegerExactCast { operand, .. }
            | LegalizedScalarInstructionKind::BooleanNot { operand } => on_value(*operand),
            LegalizedScalarInstructionKind::BitwiseAnd { left, right }
            | LegalizedScalarInstructionKind::BitwiseOr { left, right }
            | LegalizedScalarInstructionKind::BitwiseXor { left, right }
            | LegalizedScalarInstructionKind::ExactBinary { left, right, .. }
            | LegalizedScalarInstructionKind::WrappingAdd { left, right }
            | LegalizedScalarInstructionKind::WrappingSubtract { left, right }
            | LegalizedScalarInstructionKind::WrappingMultiply { left, right }
            | LegalizedScalarInstructionKind::WrappingDivide { left, right, .. }
            | LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. }
            | LegalizedScalarInstructionKind::SaturatingBinary { left, right, .. }
            | LegalizedScalarInstructionKind::Compare { left, right, .. } => {
                on_value(*left);
                on_value(*right);
            }
            LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. }
            | LegalizedScalarInstructionKind::WrappingShiftRight { value, count }
            | LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
            | LegalizedScalarInstructionKind::WrappingShiftLeft { value, count } => {
                on_value(*value);
                on_value(*count);
            }
            LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
            | LegalizedScalarInstructionKind::StaticInterrupt { .. }
            | LegalizedScalarInstructionKind::AccessLifecycle { .. }
            | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
            | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
            | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
            | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
            | LegalizedScalarInstructionKind::CoreResidentStore { .. }
            | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
            | LegalizedScalarInstructionKind::CoreResidentProject { .. }
            | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
            | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
            | LegalizedScalarInstructionKind::MachineAddress { .. }
            | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
            | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
            | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
            | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
            | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
            | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
            | LegalizedScalarInstructionKind::FxState { .. }
            | LegalizedScalarInstructionKind::RegisterAccess { .. }
            | LegalizedScalarInstructionKind::PortWrite { .. }
            | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
            | LegalizedScalarInstructionKind::AtomicFence { .. }
            | LegalizedScalarInstructionKind::SelectMachine { .. }
            | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
            | LegalizedScalarInstructionKind::AtomicAccess { .. }
            | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
            | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
            | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
            | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
            | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
            | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
            | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
            | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
            | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
            | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
            | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
            | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
            | LegalizedScalarInstructionKind::EstablishRecord { .. }
            | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
            | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
            | LegalizedScalarInstructionKind::EstablishCase { .. }
            | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
            | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
            | LegalizedScalarInstructionKind::BorrowAt { .. }
            | LegalizedScalarInstructionKind::UpgradeMutability { .. }
            | LegalizedScalarInstructionKind::EstablishReference { .. }
            | LegalizedScalarInstructionKind::ReleaseReference { .. }
            | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
            | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
            | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
            | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
            | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
            | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
            | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
            | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
            | LegalizedScalarInstructionKind::StoreStructuralField { .. }
            | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
            | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
            | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
            | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
            | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
            | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
            | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
            | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
            | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
            | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
            | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
            | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
            | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
            | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
            | LegalizedScalarInstructionKind::EstablishElementView { .. }
            | LegalizedScalarInstructionKind::ElementViewWrite { .. }
            | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
            | LegalizedScalarInstructionKind::ElementViewRead { .. }
            | LegalizedScalarInstructionKind::ElementViewLength { .. }
            | LegalizedScalarInstructionKind::Constant(_)
            | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
            | LegalizedScalarInstructionKind::Call(_)
            | LegalizedScalarInstructionKind::BoundarySettlement(_)
            | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
            | LegalizedScalarInstructionKind::TrappingBinary { .. }
            | LegalizedScalarInstructionKind::TrappingConvert { .. }
            | LegalizedScalarInstructionKind::BitwiseNot { .. }
            | LegalizedScalarInstructionKind::BitOp { .. } => {}
        }
    }
    let edge_start = outgoing_offsets[block_index] as usize;
    let edge_end = outgoing_offsets[block_index + 1] as usize;
    for edge in &outgoing_edges[edge_start..edge_end] {
        for &(_, argument) in &edge_bindings[edge.binding_start as usize..edge.binding_end as usize]
        {
            on_value(argument);
        }
        for &(value, _) in guards.outcomes(&edge.guard) {
            on_value(value);
        }
        for comparison in guards.get(&edge.guard) {
            if comparison.refine_operands {
                on_value(comparison.left);
                on_value(comparison.right);
            }
        }
    }
}

#[derive(Default)]
struct RpoPassWorklist {
    current_pass: BinaryHeap<Reverse<u32>>,
    next_pass: BinaryHeap<Reverse<u32>>,
    flags: Vec<u8>,
    current_bit: u8, // Alternates between `1` and `2` on O(1) pass swap; `current_bit ^ 3` is `next_bit`.
}

impl RpoPassWorklist {
    fn new(rpo_len: usize) -> Self {
        Self {
            current_pass: BinaryHeap::with_capacity(rpo_len),
            next_pass: BinaryHeap::with_capacity(rpo_len),
            flags: vec![0u8; rpo_len],
            current_bit: 1,
        }
    }

    #[inline]
    fn next_bit(&self) -> u8 {
        self.current_bit ^ 3
    }

    fn schedule_block(
        &mut self,
        block_index: u32,
        cur_rpo_pos: u32,
        rpo_position: &[u32],
        current_pass_active: bool,
    ) {
        let target_pos = rpo_position[block_index as usize];
        if target_pos == u32::MAX {
            return;
        }
        let slot = target_pos as usize;
        if target_pos > cur_rpo_pos {
            let bit = self.current_bit;
            if current_pass_active && (self.flags[slot] & bit) == 0 {
                self.flags[slot] |= bit;
                self.current_pass.push(Reverse(target_pos));
            }
        } else {
            let bit = self.next_bit();
            if (self.flags[slot] & bit) == 0 {
                self.flags[slot] |= bit;
                self.next_pass.push(Reverse(target_pos));
            }
        }
    }

    fn enqueue_next(&mut self, rpo_pos: u32) {
        let slot = rpo_pos as usize;
        let bit = self.next_bit();
        if (self.flags[slot] & bit) == 0 {
            self.flags[slot] |= bit;
            self.next_pass.push(Reverse(rpo_pos));
        }
    }

    fn has_next_pass(&self) -> bool {
        !self.next_pass.is_empty()
    }

    fn advance_pass(&mut self) -> bool {
        if self.next_pass.is_empty() {
            return false;
        }
        debug_assert!(self.current_pass.is_empty());
        std::mem::swap(&mut self.current_pass, &mut self.next_pass);
        self.current_bit ^= 3;
        true
    }

    fn pop_current(&mut self) -> Option<u32> {
        let Reverse(position) = self.current_pass.pop()?;
        self.flags[position as usize] &= !self.current_bit;
        Some(position)
    }
}

#[derive(Clone, Copy)]
struct OutgoingEdgeInputs<'a> {
    outgoing: &'a [OutgoingEdge],
    edge_bindings: &'a [(ValueId, ValueId)],
    block_refinements: &'a [(ValueId, ValueRange)],
    guards: &'a GuardComparisons,
    value_slots: &'a ValueSlotTable,
    value_entries: &'a [ValueSlotEntry],
}

fn update_outgoing_edges(
    inputs: OutgoingEdgeInputs<'_>,
    edge_refinements: &mut [InlineRefinements],
    edge_binding_ranges: &mut [Option<ValueRange>],
    refined_scratch: &mut Vec<(ValueId, ValueRange)>,
    mut changed_targets: Option<&mut Vec<u32>>,
) -> bool {
    let OutgoingEdgeInputs {
        outgoing,
        edge_bindings,
        block_refinements,
        guards,
        value_slots,
        value_entries,
    } = inputs;
    let mut changed = false;
    let track_refinements = !edge_refinements.is_empty();
    let track_parameters = !edge_binding_ranges.is_empty();
    for (edge_index, edge) in outgoing.iter().enumerate() {
        let mut edge_changed = false;
        let active_refinements: &[(ValueId, ValueRange)] = if track_refinements {
            refined_scratch.clear();
            refined_scratch.extend_from_slice(block_refinements);
            apply_edge_guard(
                guards,
                &edge.guard,
                value_slots,
                value_entries,
                refined_scratch,
            );
            // Drop any refinement that is no longer strictly narrower than `def`.
            if !refined_scratch.is_empty() {
                refined_scratch.retain(|(value_id, range)| {
                    lookup_def(value_slots, value_entries, *value_id)
                        .is_none_or(|base| range.min > base.min || range.max < base.max)
                });
            }
            if edge_refinements[edge_index].replace_from_slice(refined_scratch) {
                edge_changed = true;
            }
            edge_refinements[edge_index].as_slice()
        } else {
            &[]
        };
        if track_parameters {
            for binding_slot in edge.binding_start as usize..edge.binding_end as usize {
                let (_, argument) = edge_bindings[binding_slot];
                let next_range =
                    lookup_effective(argument, active_refinements, value_slots, value_entries);
                if edge_binding_ranges[binding_slot] != next_range {
                    edge_binding_ranges[binding_slot] = next_range;
                    edge_changed = true;
                }
            }
        }
        if edge_changed {
            changed = true;
            if let Some(targets) = changed_targets.as_deref_mut() {
                targets.push(edge.target);
            }
        }
    }
    changed
}

fn next_successor_block(
    source: &legalized_operations::native_geometry::NativeBody<'_>,
    block_index: usize,
    edge_cursor: &mut u32,
) -> Option<usize> {
    match &source.blocks[block_index].terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            if *edge_cursor == 0 {
                *edge_cursor = 1;
                source.block_index(successor.target)
            } else {
                None
            }
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            while *edge_cursor < 2 {
                let target_block = if *edge_cursor == 0 {
                    when_true.target
                } else {
                    when_false.target
                };
                *edge_cursor += 1;
                if let Some(target_index) = source.block_index(target_block) {
                    return Some(target_index);
                }
            }
            None
        }
        LegalizedScalarTerminator::StructuralCase { cases, .. } => {
            while (*edge_cursor as usize) < cases.len() {
                let target_block = cases[*edge_cursor as usize].target;
                *edge_cursor += 1;
                if let Some(target_index) = source.block_index(target_block) {
                    return Some(target_index);
                }
            }
            None
        }
        LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. }
        | LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::ReturnCleanup { .. } => None,
    }
}

#[derive(Default)]
pub(crate) struct ScopedRangesScratch {
    rpo: Vec<u32>,
    is_loop_header: Vec<bool>,
    value_entries: Vec<ValueSlotEntry>,
    dfs_state: crate::graph_scratch::Slab<u8>,
    dfs_stack: crate::graph_scratch::Slab<(u32, u32)>,
    outgoing_offsets: crate::graph_scratch::Slab<u32>,
    outgoing_edges: Vec<OutgoingEdge>,
    edge_bindings: Vec<(ValueId, ValueId)>,
    incoming_offsets: crate::graph_scratch::Slab<u32>,
    edge_binding_ranges: Vec<Option<ValueRange>>,
    visited_block: crate::graph_scratch::Slab<bool>,
    refined_scratch: Vec<(ValueId, ValueRange)>,
    next_refinements_scratch: Vec<(ValueId, ValueRange)>,
}

fn compute_cfg_order_into(
    source: &legalized_operations::native_geometry::NativeBody<'_>,
    entry_index: usize,
    scratch: &mut ScopedRangesScratch,
) {
    let block_count = source.blocks.len();
    let entry_u32 = entry_index as u32;
    scratch.rpo.clear();
    scratch.is_loop_header.clear();
    scratch.dfs_state.reset();
    if block_count == 1 {
        let mut cursor = 0u32;
        let mut self_loop = false;
        while let Some(target_index) = next_successor_block(source, entry_index, &mut cursor) {
            if target_index == entry_index {
                self_loop = true;
                break;
            }
        }
        scratch.rpo.push(entry_u32);
        scratch.is_loop_header.push(self_loop);
        if self_loop {
            scratch.dfs_state.push(2u8);
        }
        return;
    }
    let dfs_state = scratch.dfs_state.zeroed(block_count);
    scratch.is_loop_header.resize(block_count, false);
    let dfs_stack = &mut scratch.dfs_stack;
    dfs_stack.reset();

    dfs_state[entry_index] = 1;
    dfs_stack.push((entry_u32, 0));
    while let Some((node, edge_cursor)) = dfs_stack.last_mut() {
        let current_u32 = *node;
        let current_node = current_u32 as usize;
        if let Some(target) = next_successor_block(source, current_node, edge_cursor) {
            match dfs_state[target] {
                0 => {
                    dfs_state[target] = 1;
                    dfs_stack.push((target as u32, 0));
                }
                1 => {
                    scratch.is_loop_header[target] = true;
                }
                _ => {}
            }
        } else {
            dfs_state[current_node] = 2;
            scratch.rpo.push(current_u32);
            dfs_stack.pop();
        }
    }

    scratch.rpo.reverse();
}

#[derive(Clone, Copy)]
struct RangeJoinState<'a> {
    incoming: &'a [(u32, u32)],
    outgoing_edges: &'a [OutgoingEdge],
    edge_bindings: &'a [(ValueId, ValueId)],
    visited_block: &'a [bool],
    edge_refinements: &'a [InlineRefinements],
    edge_binding_ranges: &'a [Option<ValueRange>],
    value_slots: &'a ValueSlotTable,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum JoinMode {
    Standard,
    Widen,
    Narrow,
}

fn join_block_entry(
    block: &legalized_operations::LegalizedScalarBlock,
    state: RangeJoinState<'_>,
    value_entries: &mut [ValueSlotEntry],
    current_refinements: Option<&mut InlineRefinements>,
    next_refinements: &mut Vec<(ValueId, ValueRange)>,
    mode: JoinMode,
    mut changed_slots: Option<&mut Vec<u32>>,
) -> bool {
    let RangeJoinState {
        incoming,
        outgoing_edges,
        edge_bindings,
        visited_block,
        edge_refinements,
        edge_binding_ranges,
        value_slots,
    } = state;
    let widen_here = mode == JoinMode::Widen;
    let narrow_only = mode == JoinMode::Narrow;
    let mut changed = false;

    // 1. Join block parameters (SSA phis) across all visited incoming edges
    //    using sound convex hull (`ValueRange::union`).
    for (parameter_index, parameter) in block.parameters.iter().enumerate() {
        let Some(slot) = value_slots.slot_of(value_entries, parameter.value) else {
            continue;
        };
        let carrier = value_entries[slot].carrier;
        let mut joined: Option<ValueRange> = None;
        let mut missing_edge_argument = false;
        let mut saw_visited_edge = false;
        for &(pred_u32, flat_edge_u32) in incoming {
            if !visited_block[pred_u32 as usize] {
                continue;
            }
            saw_visited_edge = true;
            let edge = &outgoing_edges[flat_edge_u32 as usize];
            let binding_start = edge.binding_start as usize;
            let binding_end = edge.binding_end as usize;
            let bindings = &edge_bindings[binding_start..binding_end];
            let binding_pos = if bindings
                .get(parameter_index)
                .is_some_and(|&(bound_param, _)| bound_param == parameter.value)
            {
                Some(parameter_index)
            } else {
                bindings
                    .iter()
                    .position(|&(bound_param, _)| bound_param == parameter.value)
            };
            if let Some(position) = binding_pos
                && let Some(arg_range) = edge_binding_ranges[binding_start + position]
            {
                joined = Some(match joined {
                    Some(accumulated) => accumulated.union(arg_range),
                    None => arg_range,
                });
            } else {
                missing_edge_argument = true;
            }
        }
        if !saw_visited_edge {
            continue;
        }
        let next = if missing_edge_argument {
            carrier
        } else {
            joined
                .and_then(|range| range.intersect(carrier))
                .unwrap_or(carrier)
        };
        let updated = match value_entries[slot].def {
            None => next,
            Some(prev) if widen_here => ValueRange::widen(prev, prev.union(next), carrier),
            Some(prev) if narrow_only => {
                // Only accept strictly tighter intervals within the converged post-fixpoint.
                if next.min >= prev.min && next.max <= prev.max {
                    next
                } else {
                    prev
                }
            }
            Some(prev) => prev.union(next),
        };
        if value_entries[slot].def != Some(updated) {
            value_entries[slot].def = Some(updated);
            changed = true;
            if let Some(slots) = changed_slots.as_deref_mut() {
                slots.push(slot as u32);
            }
        }
    }

    let Some(current_refinements) = current_refinements else {
        return changed;
    };

    // 2. Join branch-guard refinements across all visited incoming edges:
    //    a value remains refined only if EVERY visited incoming edge refines
    //    it, and its joined range is the convex hull (`union`) of those edges.
    let mut first_edge: Option<&[(ValueId, ValueRange)]> = None;
    let mut any_empty_edge = false;
    for &(pred_u32, flat_edge_u32) in incoming {
        if !visited_block[pred_u32 as usize] {
            continue;
        }
        let edge_ref = edge_refinements[flat_edge_u32 as usize].as_slice();
        if edge_ref.is_empty() {
            any_empty_edge = true;
            break;
        }
        if first_edge.is_none() {
            first_edge = Some(edge_ref);
        }
    }

    next_refinements.clear();
    if !any_empty_edge && let Some(first) = first_edge {
        for &(value_id, r0) in first {
            let mut joined = r0;
            let mut present_on_all = true;
            let mut skipped_first = false;
            for &(pred_u32, flat_edge_u32) in incoming {
                if !visited_block[pred_u32 as usize] {
                    continue;
                }
                if !skipped_first {
                    skipped_first = true;
                    continue;
                }
                let other = edge_refinements[flat_edge_u32 as usize].as_slice();
                if let Ok(entry_index) = other.binary_search_by_key(&value_id, |(id, _)| *id) {
                    joined = joined.union(other[entry_index].1);
                } else {
                    present_on_all = false;
                    break;
                }
            }
            if !present_on_all {
                continue;
            }
            if let Some(base) = lookup_def(value_slots, value_entries, value_id)
                && joined.min <= base.min
                && joined.max >= base.max
            {
                continue;
            }
            let current_slice = current_refinements.as_slice();
            if widen_here
                && let Ok(prev_idx) = current_slice.binary_search_by_key(&value_id, |(id, _)| *id)
            {
                let prev = current_slice[prev_idx].1;
                if joined.min < prev.min || joined.max > prev.max {
                    // Growing refinement on a loop header: widen immediately
                    // to `def` (drop the refinement).
                    continue;
                }
            }
            next_refinements.push((value_id, joined));
        }
    }

    if current_refinements.replace_from_slice(next_refinements) {
        changed = true;
    }

    changed
}

fn transfer_instruction(
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
    refinements: &[(ValueId, ValueRange)],
    value_slots: &ValueSlotTable,
    value_entries: &mut [ValueSlotEntry],
    all_proved_ranges: Option<&ProvedValueRanges>,
    order_decisions: &[(ValueId, bool)],
) -> Option<usize> {
    let result = instruction.result?;
    let slot = value_slots.slot_of(value_entries, result.value)?;
    let carrier = value_entries[slot].carrier;
    let get =
        |value_id: ValueId| lookup_effective(value_id, refinements, value_slots, value_entries);

    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let computed = match &*instruction.kind() {
        LegalizedScalarInstructionKind::Constant(constant) => ValueRange::from_constant(*constant)
            .and_then(|range| range.intersect(carrier))
            .unwrap_or(carrier),
        LegalizedScalarInstructionKind::IntegerWiden { operand, .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { operand, .. } => get(*operand)
            .and_then(|range| range.intersect(carrier))
            .unwrap_or(carrier),
        LegalizedScalarInstructionKind::BitwiseAnd { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.bitwise_and(right_range, carrier)
                }
                (Some(left_range), None) if left_range.is_non_negative() => ValueRange {
                    min: 0,
                    max: left_range.max,
                }
                .intersect(carrier)
                .unwrap_or(carrier),
                (None, Some(range)) if range.is_non_negative() => ValueRange {
                    min: 0,
                    max: range.max,
                }
                .intersect(carrier)
                .unwrap_or(carrier),
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::BitwiseOr { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.bitwise_or(right_range, carrier)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.bitwise_xor(right_range, carrier)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { value, count } => {
            let word = fixed_integer_word(result.scalar_type);
            match (get(*value), get(*count), word) {
                (Some(value_range), Some(shift_range), Some(int)) => value_range
                    .shift_right(
                        shift_range,
                        int.bits() as u8,
                        int.sign() == IntegerSign::Signed,
                    )
                    .and_then(|range| range.intersect(carrier))
                    .unwrap_or(carrier),
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
        | LegalizedScalarInstructionKind::WrappingShiftLeft { value, count } => {
            let word = fixed_integer_word(result.scalar_type);
            match (get(*value), get(*count), word) {
                (Some(value_range), Some(shift_range), Some(int)) => {
                    value_range.shift_left_checked(shift_range, carrier, int.bits() as u8)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::ExactBinary {
            operator,
            left,
            right,
            ..
        } => match (get(*left), get(*right)) {
            (Some(left_range), Some(right_range)) => match operator {
                LegalizedExactIntegerOperator::Add => left_range
                    .add_exact(right_range, carrier)
                    .unwrap_or(carrier),
                LegalizedExactIntegerOperator::Subtract => left_range
                    .sub_exact(right_range, carrier)
                    .unwrap_or(carrier),
                LegalizedExactIntegerOperator::Multiply => left_range
                    .mul_exact(right_range, carrier)
                    .unwrap_or(carrier),
                LegalizedExactIntegerOperator::Divide => left_range
                    .div_by_positive(right_range, carrier)
                    .unwrap_or(carrier),
                LegalizedExactIntegerOperator::Remainder => left_range
                    .rem_by_positive(right_range, carrier)
                    .unwrap_or(carrier),
            },
            _ => carrier,
        },
        LegalizedScalarInstructionKind::WrappingAdd { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.add_wrapping(right_range, carrier)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::WrappingSubtract { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.sub_wrapping(right_range, carrier)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::WrappingMultiply { left, right } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => {
                    left_range.mul_wrapping(right_range, carrier)
                }
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::WrappingDivide { left, right, .. } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => left_range
                    .div_by_positive(right_range, carrier)
                    .unwrap_or(carrier),
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. } => {
            match (get(*left), get(*right)) {
                (Some(left_range), Some(right_range)) => left_range
                    .rem_by_positive(right_range, carrier)
                    .unwrap_or(carrier),
                _ => carrier,
            }
        }
        LegalizedScalarInstructionKind::SaturatingBinary {
            operator,
            left,
            right,
        } => match (get(*left), get(*right)) {
            (Some(left), Some(right)) => match operator {
                LegalizedSaturatingOperator::Add => left.saturating_add(right, carrier),
                LegalizedSaturatingOperator::Subtract => left.saturating_sub(right, carrier),
                LegalizedSaturatingOperator::Multiply => left.saturating_mul(right, carrier),
                LegalizedSaturatingOperator::Divide { .. } => left.saturating_div(right, carrier),
                LegalizedSaturatingOperator::Remainder { .. } => {
                    left.saturating_rem(right, carrier)
                }
            },
            _ => carrier,
        },
        LegalizedScalarInstructionKind::BitOp { operation, .. } => match operation {
            ScalarBitOperation::LeadingZeros
            | ScalarBitOperation::TrailingZeros
            | ScalarBitOperation::CountOnes => fixed_integer_word(result.scalar_type)
                .and_then(|int| {
                    ValueRange::new(0, i128::from(int.bits()))
                        .and_then(|range| range.intersect(carrier))
                })
                .unwrap_or(carrier),
            ScalarBitOperation::SwapBytes => carrier,
        },
        LegalizedScalarInstructionKind::ByteSequenceLength { .. }
        | LegalizedScalarInstructionKind::ElementViewLength { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. } => ValueRange {
            min: 0,
            max: carrier.max,
        }
        .intersect(carrier)
        .unwrap_or(carrier),
        LegalizedScalarInstructionKind::Call(call) => match call.target {
            target_vocabulary::AbstractCallTarget::Machine(callee) => all_proved_ranges
                .and_then(|all| all.machine(callee))
                .and_then(|ranges| ranges.return_range)
                .and_then(|range| range.intersect(carrier))
                .unwrap_or(carrier),
            _ => carrier,
        },
        LegalizedScalarInstructionKind::Compare {
            predicate,
            left,
            right,
            ..
        } => {
            let decided = order_decisions
                .binary_search_by_key(&result.value, |(value, _)| *value)
                .ok()
                .map(|position| order_decisions[position].1)
                .or_else(|| {
                    let left = get(*left)?;
                    let right = get(*right)?;
                    match predicate {
                        LegalizedScalarComparison::Equal => left.compare_equal(right),
                        LegalizedScalarComparison::LessThan => left.compare_less_than(right),
                        LegalizedScalarComparison::LessOrEqual => left.compare_less_or_equal(right),
                    }
                });
            match decided {
                Some(true) => ValueRange { min: 1, max: 1 },
                Some(false) => ValueRange { min: 0, max: 0 },
                None => carrier,
            }
        }
        LegalizedScalarInstructionKind::BooleanNot { operand } => match get(*operand) {
            Some(range) if range.min == 0 && range.max == 0 => ValueRange { min: 1, max: 1 },
            Some(range) if range.min == 1 && range.max == 1 => ValueRange { min: 0, max: 0 },
            _ => carrier,
        },
        // Mutable place reads, structural/memory/atomic loads, and opaque ops
        // never inherit a narrower interval than their declared scalar carrier.
        _ => carrier,
    };

    if value_entries[slot].def != Some(computed) {
        value_entries[slot].def = Some(computed);
        Some(slot)
    } else {
        None
    }
}

fn apply_edge_guard(
    guards: &GuardComparisons,
    edge: &EdgeGuard,
    value_slots: &ValueSlotTable,
    value_entries: &[ValueSlotEntry],
    refined: &mut Vec<(ValueId, ValueRange)>,
) {
    // These decisions belong to this edge only. Bind arguments from the
    // refined predecessor before joining them with any other arrival.
    for &(value, expected) in guards.outcomes(edge) {
        let Some(slot) = value_slots.slot_of(value_entries, value) else {
            continue;
        };
        if value_entries[slot].carrier != (ValueRange { min: 0, max: 1 }) {
            continue;
        }
        let Some(previous) = lookup_effective(value, refined, value_slots, value_entries) else {
            continue;
        };
        let bit = i128::from(expected);
        let decided = ValueRange { min: bit, max: bit };
        if previous != decided && previous.intersect(decided).is_some() {
            upsert_refinement(refined, value, decided);
        }
    }
    for &GuardComparison {
        predicate,
        left,
        right,
        expected,
        refine_operands,
    } in guards.get(edge)
    {
        if !refine_operands {
            continue;
        }
        let Some(left_range) = lookup_effective(left, refined, value_slots, value_entries) else {
            continue;
        };
        let Some(right_range) = lookup_effective(right, refined, value_slots, value_entries) else {
            continue;
        };
        let (new_left, new_right) = match predicate {
            LegalizedScalarComparison::Equal => left_range.refine_equal(right_range, expected),
            LegalizedScalarComparison::LessThan => {
                left_range.refine_less_than(right_range, expected)
            }
            LegalizedScalarComparison::LessOrEqual => {
                left_range.refine_less_or_equal(right_range, expected)
            }
        };
        // Keep empty refinements conservative during fixed point iteration.
        if let Some(narrower) = new_left
            && narrower != left_range
        {
            upsert_refinement(refined, left, narrower);
        }
        if let Some(narrower) = new_right
            && narrower != right_range
        {
            upsert_refinement(refined, right, narrower);
        }
    }
}

fn upsert_refinement(refined: &mut Vec<(ValueId, ValueRange)>, value: ValueId, range: ValueRange) {
    if let Some((last_value, last_range)) = refined.last_mut() {
        match (*last_value).cmp(&value) {
            std::cmp::Ordering::Less => {
                refined.push((value, range));
                return;
            }
            std::cmp::Ordering::Equal => {
                if let Some(tight) = last_range.intersect(range) {
                    *last_range = tight;
                }
                return;
            }
            std::cmp::Ordering::Greater => {}
        }
    } else {
        refined.push((value, range));
        return;
    }
    match refined.binary_search_by_key(&value, |(id, _)| *id) {
        Ok(existing_index) => {
            if let Some(tight) = refined[existing_index].1.intersect(range) {
                refined[existing_index].1 = tight;
            }
        }
        Err(insert_index) => {
            refined.insert(insert_index, (value, range));
        }
    }
}

#[cfg(test)]
mod worklist_tests {
    use super::*;

    #[test]
    fn rpo_pass_worklist_splits_same_pass_and_next_pass_and_deduplicates() {
        let rpo_position = [0u32, 1, 2, 3, u32::MAX];
        let mut worklist = RpoPassWorklist::new(4);

        // Pass 0 (`current_pass_active = false`): only <= cur_rpo_pos enters `next_pass`.
        worklist.schedule_block(3, 1, &rpo_position, false);
        worklist.schedule_block(1, 2, &rpo_position, false);
        worklist.schedule_block(1, 3, &rpo_position, false); // duplicate ignored
        worklist.schedule_block(4, 0, &rpo_position, false); // unreachable ignored
        assert!(worklist.pop_current().is_none());
        assert!(worklist.has_next_pass());

        // Advance to Pass 1: pops block at RPO 1, then schedules RPO 3 & RPO 2 in-pass
        // and back-edge RPO 1 into next_pass.
        assert!(worklist.advance_pass());
        assert_eq!(worklist.pop_current(), Some(1));
        worklist.schedule_block(3, 1, &rpo_position, true);
        worklist.schedule_block(2, 1, &rpo_position, true);
        worklist.schedule_block(2, 1, &rpo_position, true); // duplicate ignored
        worklist.schedule_block(1, 1, &rpo_position, true); // back-edge -> next_pass

        // Pops strictly in increasing RPO order: 2 then 3.
        assert_eq!(worklist.pop_current(), Some(2));
        assert_eq!(worklist.pop_current(), Some(3));
        assert_eq!(worklist.pop_current(), None);

        // Next pass contains only the back-edge header (RPO 1).
        assert!(worklist.advance_pass());
        assert_eq!(worklist.pop_current(), Some(1));
        assert_eq!(worklist.pop_current(), None);
        assert!(!worklist.advance_pass());
    }

    #[test]
    fn upsert_refinement_preserves_sorted_order_and_intersects_duplicates() {
        let mut refined = Vec::new();
        let make_value = |id: u64| ValueId::new(id).unwrap();
        upsert_refinement(
            &mut refined,
            make_value(10),
            ValueRange { min: 0, max: 100 },
        );
        upsert_refinement(&mut refined, make_value(20), ValueRange { min: 5, max: 50 });
        upsert_refinement(
            &mut refined,
            make_value(20),
            ValueRange { min: 10, max: 40 },
        );
        upsert_refinement(&mut refined, make_value(5), ValueRange { min: 1, max: 9 });
        upsert_refinement(
            &mut refined,
            make_value(10),
            ValueRange { min: 20, max: 80 },
        );
        assert_eq!(
            refined,
            vec![
                (make_value(5), ValueRange { min: 1, max: 9 }),
                (make_value(10), ValueRange { min: 20, max: 80 }),
                (make_value(20), ValueRange { min: 10, max: 40 }),
            ]
        );
    }
}
