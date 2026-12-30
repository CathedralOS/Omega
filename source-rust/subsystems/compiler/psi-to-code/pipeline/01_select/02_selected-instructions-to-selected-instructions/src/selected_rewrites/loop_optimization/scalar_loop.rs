// General scalar counted loop optimization and certified associative reduction
// splitting over `SelectedFunction`.
//
// Extends `SelectedLoopOptimization` beyond 128-bit packed vector loops:
// - Certified modular integer reductions (`WrappingAddI64`, `WrappingMultiplyI64`,
//   `BitwiseXorI64`, `BitwiseOrI64`, `BitwiseAndI64`, matching Omega's
//   `pressure_order/certificate.rs` rules) split into two independent accumulator
//   chains (`acc` and `acc_odd`) with an epilogue combine before the untouched
//   original loop cleanup tail.
// - Strict IEEE-754 floating-point reductions and non-associative integer
//   recurrences (`WrappingSubtractI64`, etc.) are NEVER split or reassociated;
//   they use `SequentialDuplicate2` to amortize branch/IV overhead while
//   preserving exact iteration-by-iteration evaluation order.
// - Dependence-free scalar loops (read-only or Stage-03 + stride-proven disjoint
//   stores) interleave two independent iterations with fresh temporary registers.
// - Unproved aliasing stores fail closed (`KeepScalar`).

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
use selected_instruction_analyses::loop_optimization::{
    LoopDependenceVerdict, classify_stage03_disjointness,
};
use selected_instructions::{
    MemoryEffect, SelectedBlock, SelectedBlockId, SelectedConstraintKeys, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccess, SelectedOperand, SelectedSuccessor,
    SelectedTerminator, SelectedValueRanges, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType};
use std::sync::Arc;
use target::Architecture;
use target_vocabulary::LegalizedStructuralContract;

use super::counted_loop::{HeaderSetup, LoopBound, block_index, counted_loops};
use super::widening::widen_lane_equivalent_instruction;

/// Certified associative and commutative 64-bit modular integer reduction
/// operations matching Omega's `pressure_order::certificate` rules.
///
/// IEEE-754 floating-point operations and non-associative integer operations
/// (such as subtraction) are intentionally excluded so strict evaluation order
/// is preserved by default.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CertifiedReductionOp {
    WrappingAddI64,
    WrappingMultiplyI64,
    BitwiseXorI64,
    BitwiseOrI64,
    BitwiseAndI64,
}

impl CertifiedReductionOp {
    pub(crate) const fn from_instruction_kind(kind: SelectedInstructionKind) -> Option<Self> {
        #[allow(clippy::wildcard_enum_match_arm)]
        match kind {
            SelectedInstructionKind::WrappingAddI64 => Some(Self::WrappingAddI64),
            SelectedInstructionKind::WrappingMultiplyI64 => Some(Self::WrappingMultiplyI64),
            SelectedInstructionKind::BitwiseXorI64 => Some(Self::BitwiseXorI64),
            SelectedInstructionKind::BitwiseOrI64 => Some(Self::BitwiseOrI64),
            SelectedInstructionKind::BitwiseAndI64 => Some(Self::BitwiseAndI64),
            _ => None,
        }
    }

    pub(crate) const fn identity_value(self) -> IntegerValue {
        match self {
            Self::WrappingAddI64 | Self::BitwiseXorI64 | Self::BitwiseOrI64 => {
                IntegerValue::Unsigned(0)
            }
            Self::WrappingMultiplyI64 => IntegerValue::Unsigned(1),
            Self::BitwiseAndI64 => IntegerValue::Unsigned(u64::MAX as u128),
        }
    }
}

/// One certified loop-carried reduction accumulator updated in place inside the loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CertifiedReductionAccumulator {
    pub(crate) accumulator: VirtualRegisterId,
    pub(crate) instruction_index: usize,
    pub(crate) op: CertifiedReductionOp,
    pub(crate) constraint: RegisterConstraintKey,
}

/// Discovered canonical single-body scalar counted loop.
#[derive(Clone, Debug)]
pub(crate) struct ScalarCountedLoop {
    pub(crate) preheader_block: SelectedBlockId,
    pub(crate) header_block: SelectedBlockId,
    header_setup: HeaderSetup,
    pub(crate) body_block: SelectedBlockId,
    pub(crate) induction_variable: VirtualRegisterId,
    pub(crate) step: u64,
    pub(crate) step_instruction_index: usize,
    pub(crate) bound: LoopBound,
    pub(crate) certified_reductions: Vec<CertifiedReductionAccumulator>,
    pub(crate) has_ordered_carried_dependence: bool,
    pub(crate) has_stores: bool,
    pub(crate) has_overlapping_stride: bool,
    pub(crate) destination_place: Option<PlaceId>,
    pub(crate) source_places: Vec<PlaceId>,
}

/// Chosen transformation strategy for a canonical scalar counted loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScalarLoopStrategy {
    /// Split certified associative reductions across 2 independent accumulator
    /// chains and combine once before the cleanup tail.
    CertifiedReductionInterleave2 {
        reductions: Vec<CertifiedReductionAccumulator>,
    },
    /// Interleave 2 dependence-free iterations with independent temporary chains.
    IndependentInterleave2,
    /// Duplicate 2 iterations sequentially, preserving exact evaluation order
    /// for IEEE-754 float accumulations or non-associative carried recurrences.
    SequentialDuplicate2,
    /// Leave the scalar loop untouched (fail-closed).
    KeepScalar,
}

/// Summary of scalar loop and certified reduction rewrites applied to a function.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ScalarLoopOptimizationReport {
    pub(crate) certified_reduction_loops: usize,
    pub(crate) interleaved_scalar_loops: usize,
    pub(crate) sequentially_duplicated_loops: usize,
}

impl ScalarLoopOptimizationReport {
    pub(crate) const fn total_rewritten(self) -> usize {
        self.certified_reduction_loops
            + self.interleaved_scalar_loops
            + self.sequentially_duplicated_loops
    }
}

/// Coordinate with `vector_promotion::loop_unroll` so early full expansion of
/// constant-bound loops within the full unroller’s instruction budget does not
/// destroy a 128-bit loop before `SelectedLoopOptimization` can widen it to AVX2.
pub(crate) fn should_defer_tiny_unroll_to_loop_optimization(
    function: &SelectedFunction,
    body_block_indices: &[usize],
    trip_count: usize,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    if body_block_indices.len() != 1 || trip_count < 2 {
        return false;
    }
    if environment.target().architecture != Architecture::X86_64 {
        return false;
    }
    let body = &function.blocks[body_block_indices[0]];
    let mut has_128_load = false;
    let mut has_128_store = false;
    let mut step_index = None;
    for (index, instruction) in body.instructions.iter().enumerate() {
        match instruction.kind {
            SelectedInstructionKind::PackedLoad128Indexed { .. } => has_128_load = true,
            SelectedInstructionKind::PackedStore128Indexed { .. } => has_128_store = true,
            SelectedInstructionKind::WrappingAddI64Immediate { offset } if offset > 0 => {
                step_index = Some(index);
            }
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore128Streaming { .. }
            | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
            | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
            | SelectedInstructionKind::PackedStore32Indexed
            | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
            | SelectedInstructionKind::PackedLoad256Indexed { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. }
            | SelectedInstructionKind::PackedStore64Indexed { .. }
            | SelectedInstructionKind::PackedLoad128Pair { .. }
            | SelectedInstructionKind::PackedStore128Pair { .. }
            | SelectedInstructionKind::PackedLoadInteger512 { .. }
            | SelectedInstructionKind::PackedStoreInteger512 { .. }
            | SelectedInstructionKind::PackedLoad512 { .. }
            | SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedStore512 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::PackedLoad256Frame { .. }
            | SelectedInstructionKind::PackedLoad512Frame { .. }
            | SelectedInstructionKind::PackedLoad128Frame { .. }
            | SelectedInstructionKind::PackedStore256Frame { .. }
            | SelectedInstructionKind::PackedStore512Frame { .. }
            | SelectedInstructionKind::PackedStore128Frame { .. }
            | SelectedInstructionKind::PackedLoad128FramePair { .. }
            | SelectedInstructionKind::PackedStore128FramePair { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(memory)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(call_return)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
        }
    }
    if !has_128_load || !has_128_store {
        return false;
    }
    let Some(step_instruction_index) = step_index else {
        return false;
    };
    let keys = environment.selected_keys();
    body.instructions
        .iter()
        .enumerate()
        .all(|(index, instruction)| {
            index == step_instruction_index
                || widen_lane_equivalent_instruction(instruction.kind, &keys).is_some()
        })
}

/// Discover and transform qualifying general scalar counted loops and certified
/// associative reductions in `function`.
#[cfg(test)]
pub(crate) fn optimize_function_scalar_loops(
    function: &mut SelectedFunction,
    structural: Option<&LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> ScalarLoopOptimizationReport {
    optimize_function_scalar_loops_with_profile(
        function,
        structural,
        environment,
        ranges,
        None,
        None,
    )
}

/// Discover and transform qualifying scalar counted loops using optional
/// empirical block hotness and the selected CPU microarchitecture frontend budget.
pub(crate) fn optimize_function_scalar_loops_with_profile(
    function: &mut SelectedFunction,
    structural: Option<&LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
    hotness: Option<&selected_instruction_analyses::BlockHotness>,
    microarch: Option<&selected_instruction_analyses::simd_cost::SimdProfile>,
) -> ScalarLoopOptimizationReport {
    let original_blocks = function.blocks.len();
    let keys = environment.selected_keys();
    let candidates = discover_counted_scalar_loops(function);
    let mut report = ScalarLoopOptimizationReport::default();

    for candidate in candidates {
        if let Some(body_index) = block_index(function, candidate.body_block) {
            if hotness.is_some_and(|profile| {
                profile.has_empirical_profile() && profile.is_cold(body_index)
            }) {
                continue;
            }
            if let Some(model) = microarch
                && model.frontend.hot_loop_op_limit > 0
                && function.blocks[body_index]
                    .instructions
                    .len()
                    .saturating_mul(2)
                    > model.frontend.hot_loop_op_limit as usize
            {
                continue;
            }
        }
        let strategy = classify_scalar_loop(&candidate, structural);
        if strategy == ScalarLoopStrategy::KeepScalar {
            continue;
        }
        if emit_scalar_loop_transformation(function, &candidate, &strategy, environment, &keys) {
            match strategy {
                ScalarLoopStrategy::CertifiedReductionInterleave2 { .. } => {
                    report.certified_reduction_loops += 1;
                }
                ScalarLoopStrategy::IndependentInterleave2 => {
                    report.interleaved_scalar_loops += 1;
                }
                ScalarLoopStrategy::SequentialDuplicate2 => {
                    report.sequentially_duplicated_loops += 1;
                }
                ScalarLoopStrategy::KeepScalar => {}
            }
        }
    }

    if function.blocks.len() != original_blocks
        && let Some(ranges) = ranges
    {
        Arc::make_mut(ranges).after_loop_vectorization(function, original_blocks);
    }
    report
}

/// Classify a discovered scalar counted loop into its sound transformation strategy.
pub(crate) fn classify_scalar_loop(
    candidate: &ScalarCountedLoop,
    structural: Option<&LegalizedStructuralContract>,
) -> ScalarLoopStrategy {
    let Some(wide_step) = candidate.step.checked_mul(2) else {
        return ScalarLoopStrategy::KeepScalar;
    };
    if i32::try_from(wide_step).is_err() {
        return ScalarLoopStrategy::KeepScalar;
    }
    if let LoopBound::Constant(limit) = candidate.bound
        && limit < wide_step
    {
        return ScalarLoopStrategy::KeepScalar;
    }

    // Memory dependence verdict: read-only loops are trivially independent;
    // loops with stores require Stage-03 disjointness and non-overlapping strides.
    let memory_independent = if !candidate.has_stores {
        true
    } else if candidate.has_overlapping_stride {
        false
    } else if let Some(destination_place) = candidate.destination_place {
        matches!(
            classify_stage03_disjointness(structural, destination_place, &candidate.source_places),
            LoopDependenceVerdict::ExclusiveDestinationDisjointSources { .. }
        )
    } else {
        false
    };

    if !memory_independent {
        return ScalarLoopStrategy::KeepScalar;
    }

    if !candidate.certified_reductions.is_empty() && !candidate.has_ordered_carried_dependence {
        return ScalarLoopStrategy::CertifiedReductionInterleave2 {
            reductions: candidate.certified_reductions.clone(),
        };
    }
    if candidate.certified_reductions.is_empty() && !candidate.has_ordered_carried_dependence {
        return ScalarLoopStrategy::IndependentInterleave2;
    }
    // Ordered loop-carried dependence (e.g. strict IEEE-754 float reduction or
    // non-associative integer recurrence): duplicate sequentially to preserve
    // exact iteration order.
    ScalarLoopStrategy::SequentialDuplicate2
}

/// Discover all canonical single-header counted scalar loops in `function`.
pub(crate) fn discover_counted_scalar_loops(function: &SelectedFunction) -> Vec<ScalarCountedLoop> {
    counted_loops(function)
        .filter_map(|control| {
            let analysis = analyze_scalar_body(
                function,
                control.body,
                control.header_block,
                control.induction_variable,
                control.step,
                control.step_instruction_index,
            )?;
            Some(ScalarCountedLoop {
                preheader_block: control.preheader_block,
                header_block: control.header_block,
                header_setup: control.header_setup,
                body_block: control.body.id,
                induction_variable: control.induction_variable,
                step: control.step,
                step_instruction_index: control.step_instruction_index,
                bound: control.bound,
                certified_reductions: analysis.certified_reductions,
                has_ordered_carried_dependence: analysis.has_ordered_carried_dependence,
                has_stores: analysis.has_stores,
                has_overlapping_stride: analysis.has_overlapping_stride,
                destination_place: analysis.destination_place,
                source_places: analysis.source_places,
            })
        })
        .collect()
}

struct ScalarBodyAnalysis {
    certified_reductions: Vec<CertifiedReductionAccumulator>,
    has_ordered_carried_dependence: bool,
    has_stores: bool,
    has_overlapping_stride: bool,
    destination_place: Option<PlaceId>,
    source_places: Vec<PlaceId>,
}

fn analyze_scalar_body(
    function: &SelectedFunction,
    body: &SelectedBlock,
    header_id: SelectedBlockId,
    induction_variable: VirtualRegisterId,
    step: u64,
    step_instruction_index: usize,
) -> Option<ScalarBodyAnalysis> {
    if body.instructions.len() < 2 {
        return None;
    }

    // Track per-vreg def/use counts inside `body` to distinguish loop-carried
    // accumulators from per-iteration temporaries.
    let mut defined_in_body: Vec<VirtualRegisterId> = Vec::new();
    let mut carried_vregs: Vec<VirtualRegisterId> = Vec::new();
    let mut has_stores = false;
    let mut has_overlapping_stride = false;
    let mut destination_place: Option<PlaceId> = None;
    let mut source_places: Vec<PlaceId> = Vec::new();

    for (index, instruction) in body.instructions.iter().enumerate() {
        if !instruction.provenance.work_slice().is_empty()
            || !instruction.provenance.edges_slice().is_empty()
            || instruction.provenance.has_any_obligations()
            || instruction.kind.is_call_or_barrier()
            || instruction.kind.effect().may_trap
            || !instruction.implicit_uses.is_empty()
            || !instruction.implicit_defs.is_empty()
        {
            return None;
        }
        // Reject packed vector ops here; those belong to the vector loop optimizer.
        if instruction.kind.vector_metadata().is_some() {
            return None;
        }
        for operand in &instruction.operands {
            if operand.fixed_view.is_some() || operand.early_clobber {
                return None;
            }
        }
        if index == step_instruction_index {
            continue;
        }

        // Check memory access stride and structural place provenance.
        match instruction.kind {
            SelectedInstructionKind::LoadIndexed {
                byte_size, scale, ..
            } => {
                let [base_op, index_op, _dst_op] = instruction.operands.as_slice() else {
                    return None;
                };
                if index_op.virtual_register != induction_variable {
                    return None;
                }
                if u64::from(scale).saturating_mul(step) < u64::from(byte_size) {
                    has_overlapping_stride = true;
                }
                if let Some(place) = structural_place(function, base_op.virtual_register)
                    && !source_places.contains(&place)
                {
                    source_places.push(place);
                }
            }
            SelectedInstructionKind::StoreIndexed {
                byte_size, scale, ..
            } => {
                has_stores = true;
                let [base_op, index_op, _val_op] = instruction.operands.as_slice() else {
                    return None;
                };
                if index_op.virtual_register != induction_variable {
                    return None;
                }
                if u64::from(scale).saturating_mul(step) < u64::from(byte_size) {
                    has_overlapping_stride = true;
                }
                let place = structural_place(function, base_op.virtual_register);
                match (destination_place, place) {
                    (None, Some(found)) => destination_place = Some(found),
                    (Some(existing), Some(found)) if existing == found => {}
                    _ => {
                        // Multiple or unknown store destinations fail closed.
                        return None;
                    }
                }
            }
            kind @ (selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(
                packed_integer_arithmetic
            )
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(call_return)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic))
                if matches!(
                    kind.effect().memory,
                    MemoryEffect::Write | MemoryEffect::CallOrBarrier
                ) =>
            {
                // Unknown store form: fail closed.
                return None;
            }
            SelectedInstructionKind::LoadPacked { .. }
            | SelectedInstructionKind::StorePacked { .. }
            | SelectedInstructionKind::Store { .. }
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::Load8Indexed
            | SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
            | SelectedInstructionKind::Load64Indexed
            | SelectedInstructionKind::CompareMemI64 { .. }
            | SelectedInstructionKind::CompareMemI64Immediate { .. }
            | SelectedInstructionKind::AddMemI64 { .. }
            | SelectedInstructionKind::Load64 { .. }
            | SelectedInstructionKind::Load64Pair { .. }
            | SelectedInstructionKind::Store64Pair { .. }
            | SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Store64 { .. }
            | SelectedInstructionKind::ImageAddress { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(call_return)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
        }

        // Identify writes to vregs that are also read before being defined in the
        // body (or used via `UseDef` / self-update `dst = op(dst, rhs)`).
        let mut instruction_uses: Vec<VirtualRegisterId> = Vec::new();
        let mut instruction_defs: Vec<VirtualRegisterId> = Vec::new();
        for operand in &instruction.operands {
            match operand.access {
                RegisterOperandAccess::Use => instruction_uses.push(operand.virtual_register),
                RegisterOperandAccess::Def => instruction_defs.push(operand.virtual_register),
                RegisterOperandAccess::UseDef => {
                    instruction_uses.push(operand.virtual_register);
                    instruction_defs.push(operand.virtual_register);
                }
            }
        }
        for &vreg in &instruction_defs {
            if vreg == induction_variable {
                return None;
            }
            let read_in_same_instruction = instruction_uses.contains(&vreg);
            let already_defined = defined_in_body.contains(&vreg);
            if read_in_same_instruction && !already_defined {
                if !carried_vregs.contains(&vreg) {
                    carried_vregs.push(vreg);
                }
            } else if !already_defined {
                defined_in_body.push(vreg);
            }
        }
    }

    // Reject if any non-carried body temporary escapes outside `body` (or `header`).
    for block in &function.blocks {
        if block.id == body.id || block.id == header_id {
            continue;
        }
        for instruction in &block.instructions {
            for operand in &instruction.operands {
                if defined_in_body.contains(&operand.virtual_register) {
                    return None;
                }
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            if defined_in_body.contains(&operand.virtual_register) {
                return None;
            }
        }
    }

    // Classify every carried vreg as either a certified associative reduction
    // or an ordered carried dependence.
    let mut certified_reductions = Vec::new();
    let mut has_ordered_carried_dependence = false;

    for &carried in &carried_vregs {
        let mut touching_indices: Vec<usize> = Vec::new();
        for (index, instruction) in body.instructions.iter().enumerate() {
            if index == step_instruction_index {
                continue;
            }
            if instruction
                .operands
                .iter()
                .any(|operand| operand.virtual_register == carried)
            {
                touching_indices.push(index);
            }
        }
        if touching_indices.len() == 1 {
            let instruction_index = touching_indices[0];
            let instruction = &body.instructions[instruction_index];
            if let Some(reduction_operation) =
                CertifiedReductionOp::from_instruction_kind(instruction.kind)
                && is_pure_binary_reduction_update(instruction, carried)
            {
                certified_reductions.push(CertifiedReductionAccumulator {
                    accumulator: carried,
                    instruction_index,
                    op: reduction_operation,
                    constraint: instruction.constraint,
                });
                continue;
            }
        }
        has_ordered_carried_dependence = true;
    }

    Some(ScalarBodyAnalysis {
        certified_reductions,
        has_ordered_carried_dependence,
        has_stores,
        has_overlapping_stride,
        destination_place,
        source_places,
    })
}

/// Check whether `instruction` is a clean 3-operand binary update
/// `acc = op(acc, rhs)` or `acc = op(rhs, acc)` where `rhs != acc`.
fn is_pure_binary_reduction_update(
    instruction: &SelectedInstruction,
    accumulator: VirtualRegisterId,
) -> bool {
    let [lhs, rhs, destination] = instruction.operands.as_slice() else {
        return false;
    };
    if destination.access != RegisterOperandAccess::Def
        || destination.virtual_register != accumulator
    {
        return false;
    }
    if lhs.access != RegisterOperandAccess::Use || rhs.access != RegisterOperandAccess::Use {
        return false;
    }
    (lhs.virtual_register == accumulator && rhs.virtual_register != accumulator)
        || (rhs.virtual_register == accumulator && lhs.virtual_register != accumulator)
}

fn structural_place(function: &SelectedFunction, register: VirtualRegisterId) -> Option<PlaceId> {
    let virtual_register = function
        .virtual_registers
        .iter()
        .find(|entry| entry.id == register)?;
    match virtual_register.origin {
        VirtualRegisterOrigin::StructuralParameter { place, .. }
        | VirtualRegisterOrigin::StructuralObservation { place, .. }
        | VirtualRegisterOrigin::AbiTransport { place, .. } => Some(place),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::InstructionResult { .. } => None,
    }
}

fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

fn next_inst_id(function: &SelectedFunction) -> u32 {
    function
        .instructions_and_terminators()
        .map(|row| row.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1)
}

fn next_block_id(function: &SelectedFunction) -> u32 {
    function
        .blocks
        .iter()
        .map(|block| block.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1)
}

fn push_virtual_register(
    function: &mut SelectedFunction,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let next_raw = function
        .virtual_registers
        .iter()
        .map(|vreg| vreg.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);
    let id = VirtualRegisterId(next_raw);
    std::sync::Arc::make_mut(&mut function.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id,
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    id
}

fn vreg_meta(
    function: &SelectedFunction,
    register: VirtualRegisterId,
) -> Option<(RegisterClassId, ScalarType)> {
    function
        .virtual_registers
        .iter()
        .find(|entry| entry.id == register)
        .map(|entry| (entry.class, entry.scalar_type))
}

fn build_instruction(
    next_id: &mut u32,
    kind: SelectedInstructionKind,
    constraint: RegisterConstraintKey,
    virtual_registers: &[VirtualRegisterId],
    environment: &ValidatedTargetRegisterEnvironment,
    provenance: SelectedInstructionProvenance,
) -> Option<SelectedInstruction> {
    let row = environment.constraint(constraint)?;
    if row.operands.len() != virtual_registers.len() {
        return None;
    }
    let id = SelectedInstructionId(*next_id);
    *next_id += 1;
    let operands = row
        .operands
        .iter()
        .zip(virtual_registers.iter().copied())
        .enumerate()
        .map(|(index, (row_operand, vreg))| SelectedOperand {
            operand: index as u16,
            virtual_register: vreg,
            access: row_operand.access,
            class: row_operand.class,
            fixed_view: row_operand.fixed_view,
            tied_to: row_operand.tied_to,
            early_clobber: row_operand.early_clobber,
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
        provenance,
    })
}

fn lookup_mapped(
    map: &[(VirtualRegisterId, VirtualRegisterId)],
    key: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    map.iter()
        .rev()
        .find_map(|&(original, mapped)| (original == key).then_some(mapped))
}

/// Emit the 2x scalar loop transformation (`CertifiedReductionInterleave2`,
/// `IndependentInterleave2`, or `SequentialDuplicate2`) ahead of the untouched
/// original scalar loop (which serves as the exact 0..1 odd-iteration tail).
fn emit_scalar_loop_transformation(
    function: &mut SelectedFunction,
    candidate: &ScalarCountedLoop,
    strategy: &ScalarLoopStrategy,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    emit_scalar_loop_inner(function, candidate, strategy, environment, keys).is_some()
}

fn emit_scalar_loop_inner(
    function: &mut SelectedFunction,
    candidate: &ScalarCountedLoop,
    strategy: &ScalarLoopStrategy,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Option<()> {
    let wide_step = candidate.step.checked_mul(2)?;
    let step_offset = i32::try_from(candidate.step).ok()?;
    let wide_step_offset = i32::try_from(wide_step).ok()?;

    let preheader_index = block_index(function, candidate.preheader_block)?;
    let header_index = block_index(function, candidate.header_block)?;
    let body_index = block_index(function, candidate.body_block)?;

    let header_origin = function.blocks[header_index].origin;
    let body_origin = function.blocks[body_index].origin;
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader_index].terminator
    else {
        return None;
    };
    let preheader_jump_successor = successor.clone();
    let edge_to = |block: SelectedBlockId| SelectedSuccessor {
        block,
        ..preheader_jump_successor.clone()
    };

    let reductions = match strategy {
        ScalarLoopStrategy::CertifiedReductionInterleave2 { reductions } => reductions.as_slice(),
        ScalarLoopStrategy::IndependentInterleave2 | ScalarLoopStrategy::SequentialDuplicate2 => {
            &[]
        }
        ScalarLoopStrategy::KeepScalar => return None,
    };

    let mut next_instruction_id = next_inst_id(function);
    let mut next_block_raw = next_block_id(function);

    let reduction_init_id = (!reductions.is_empty()).then(|| {
        let id = SelectedBlockId(next_block_raw);
        next_block_raw += 1;
        id
    });
    let wide_guard_id = SelectedBlockId(next_block_raw);
    next_block_raw += 1;
    let wide_rem_id = matches!(candidate.bound, LoopBound::Runtime(_)).then(|| {
        let id = SelectedBlockId(next_block_raw);
        next_block_raw += 1;
        id
    });
    let wide_body_id = SelectedBlockId(next_block_raw);
    next_block_raw += 1;
    let reduction_combine_id = (!reductions.is_empty()).then(|| {
        let id = SelectedBlockId(next_block_raw);
        next_block_raw += 1;
        id
    });

    // Target block on exit from `wide_guard` (combines split accumulators when present).
    let guard_exit_target = reduction_combine_id.unwrap_or(candidate.header_block);
    // Entry block reached from `preheader`.
    let entry_target = reduction_init_id.unwrap_or(wide_guard_id);

    let mut new_blocks = Vec::with_capacity(5);
    let mut odd_acc_pairs: Vec<(CertifiedReductionAccumulator, VirtualRegisterId)> =
        Vec::with_capacity(reductions.len());

    // 1. Optional `reduction_init` block: materialize each `acc_odd = identity`.
    if let Some(init_id) = reduction_init_id {
        let mut init_insts = Vec::with_capacity(reductions.len());
        for &reduction in reductions {
            let (acc_class, acc_scalar_type) = vreg_meta(function, reduction.accumulator)?;
            let mat_id = SelectedInstructionId(next_instruction_id);
            let odd_acc = push_virtual_register(function, acc_class, acc_scalar_type, mat_id, 0);
            let mat_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        reduction.op.identity_value(),
                    )
                    .expect("selected immediate fits 64 bits"),
                },
                keys.materialize_i64,
                &[odd_acc],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            init_insts.push(mat_instruction);
            odd_acc_pairs.push((reduction, odd_acc));
        }
        let init_jump = build_instruction(
            &mut next_instruction_id,
            SelectedInstructionKind::Jump,
            keys.jump,
            &[],
            environment,
            SelectedInstructionProvenance::default(),
        )?;
        new_blocks.push(SelectedBlock {
            id: init_id,
            origin: header_origin,
            instructions: init_insts,
            terminator: SelectedTerminator::Jump {
                instruction: init_jump,
                successor: edge_to(wide_guard_id),
            },
        });
    }

    // 2. Build `wide_body`:
    //    - Compute `iv_next = iv + step`
    //    - Emit iteration 0 (cloning non-step instructions with fresh temporaries)
    //    - Emit iteration 1 (using `iv_next`, fresh temporaries, and `acc_odd` for certified reductions)
    //    - Step `iv = iv + 2 * step`
    let original_body_instructions = function.blocks[body_index].instructions.clone();
    let mut wide_body_instructions = Vec::with_capacity(original_body_instructions.len() * 2 + 2);
    let mut wide_memory_accesses: Vec<SelectedMemoryAccess> = Vec::new();

    let add_row = environment.constraint(keys.add_i64_immediate)?;
    let iv_class = add_row.operands.get(1).map(|operand| operand.class)?;
    let iv_next_inst_id = SelectedInstructionId(next_instruction_id);
    let iv_next_vreg =
        push_virtual_register(function, iv_class, u64_scalar_type(), iv_next_inst_id, 1);
    let iv_next_instruction = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::WrappingAddI64Immediate {
            offset: step_offset,
        },
        keys.add_i64_immediate,
        &[candidate.induction_variable, iv_next_vreg],
        environment,
        SelectedInstructionProvenance::default(),
    )?;
    wide_body_instructions.push(iv_next_instruction);

    // Collect carried vregs so we preserve them across iteration 0 and map only
    // certified reduction accumulators to `acc_odd` in iteration 1.
    let mut carried_set: Vec<VirtualRegisterId> = Vec::new();
    for &reduction in reductions {
        carried_set.push(reduction.accumulator);
    }
    if matches!(strategy, ScalarLoopStrategy::SequentialDuplicate2) {
        // Any register read and written in the same body instruction is carried.
        for (index, instruction) in original_body_instructions.iter().enumerate() {
            if index == candidate.step_instruction_index {
                continue;
            }
            for operand in &instruction.operands {
                let is_self_update_def = operand.access == RegisterOperandAccess::Def
                    && instruction.operands.iter().any(|other| {
                        other.access == RegisterOperandAccess::Use
                            && other.virtual_register == operand.virtual_register
                    });
                if (is_self_update_def || operand.access == RegisterOperandAccess::UseDef)
                    && !carried_set.contains(&operand.virtual_register)
                {
                    carried_set.push(operand.virtual_register);
                }
            }
        }
    }

    // Clone one iteration (iter_idx = 0 uses `iv` and `acc`; iter_idx = 1 uses `iv_next` and `acc_odd`).
    for iter_index in 0..2usize {
        let mut iter_map: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
        if iter_index == 1 {
            iter_map.push((candidate.induction_variable, iv_next_vreg));
            for &(reduction, odd_acc) in &odd_acc_pairs {
                iter_map.push((reduction.accumulator, odd_acc));
            }
        }

        for (position, original) in original_body_instructions.iter().enumerate() {
            if position == candidate.step_instruction_index {
                continue;
            }
            let instruction_id = SelectedInstructionId(next_instruction_id);
            next_instruction_id += 1;

            let mut operands = Vec::with_capacity(original.operands.len());
            for (operand_position, orig_operand) in original.operands.iter().enumerate() {
                let virtual_register = match orig_operand.access {
                    RegisterOperandAccess::Def => {
                        if let Some(mapped) =
                            lookup_mapped(&iter_map, orig_operand.virtual_register)
                        {
                            mapped
                        } else if carried_set.contains(&orig_operand.virtual_register) {
                            orig_operand.virtual_register
                        } else {
                            let (orig_class, orig_type) =
                                vreg_meta(function, orig_operand.virtual_register)?;
                            let fresh = push_virtual_register(
                                function,
                                orig_class,
                                orig_type,
                                instruction_id,
                                operand_position as u16,
                            );
                            iter_map.push((orig_operand.virtual_register, fresh));
                            fresh
                        }
                    }
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef => {
                        lookup_mapped(&iter_map, orig_operand.virtual_register)
                            .unwrap_or(orig_operand.virtual_register)
                    }
                };
                operands.push(SelectedOperand {
                    virtual_register,
                    ..*orig_operand
                });
            }

            if let Some(existing_access) = function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == original.id)
                .cloned()
            {
                wide_memory_accesses.push(SelectedMemoryAccess {
                    instruction: instruction_id,
                    ..existing_access
                });
            }

            wide_body_instructions.push(SelectedInstruction {
                id: instruction_id,
                kind: original.kind,
                constraint: original.constraint,
                operands: operands.into(),
                implicit_uses: original.implicit_uses,
                implicit_defs: original.implicit_defs,
                clobbers: original.clobbers,
                provenance: original.provenance.clone(),
            });
        }
    }

    let orig_step_instruction = &original_body_instructions[candidate.step_instruction_index];
    let wide_step_instruction = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::WrappingAddI64Immediate {
            offset: wide_step_offset,
        },
        keys.add_i64_immediate,
        &[candidate.induction_variable, candidate.induction_variable],
        environment,
        orig_step_instruction.provenance.clone(),
    )?;
    wide_body_instructions.push(wide_step_instruction);

    let wide_body_jump = build_instruction(
        &mut next_instruction_id,
        SelectedInstructionKind::Jump,
        keys.jump,
        &[],
        environment,
        SelectedInstructionProvenance::default(),
    )?;
    let wide_body_block = SelectedBlock {
        id: wide_body_id,
        origin: body_origin,
        instructions: wide_body_instructions,
        terminator: SelectedTerminator::Jump {
            instruction: wide_body_jump,
            successor: edge_to(wide_guard_id),
        },
    };

    // 3. Emit overflow-free `wide_guard` (and `wide_rem` for runtime bounds).
    match candidate.bound {
        LoopBound::Constant(limit) => {
            let max_start = limit.checked_sub(wide_step)?;
            let exclusive_cutoff = max_start.checked_add(1)?;
            let compare_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                        exclusive_cutoff,
                    ),
                },
                keys.compare_i64_immediate,
                &[candidate.induction_variable],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: wide_guard_id,
                origin: header_origin,
                instructions: vec![compare_instruction],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_instruction,
                    when_less: edge_to(wide_body_id),
                    when_not_less: edge_to(guard_exit_target),
                },
            });
        }
        LoopBound::Runtime(limit_reg) => {
            let rem_block_id = wide_rem_id.expect("runtime bound allocates remaining check block");
            let cmp_bound = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[candidate.induction_variable, limit_reg],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_bound = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: wide_guard_id,
                origin: header_origin,
                instructions: vec![cmp_bound],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_bound,
                    when_less: edge_to(rem_block_id),
                    when_not_less: edge_to(guard_exit_target),
                },
            });

            let sub_row = environment.constraint(keys.subtract_i64)?;
            let rem_class = sub_row.operands.get(2).map(|operand| operand.class)?;
            let rem_inst_id = SelectedInstructionId(next_instruction_id);
            let remaining_register =
                push_virtual_register(function, rem_class, u64_scalar_type(), rem_inst_id, 2);
            let subtraction_instruction = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.subtract_i64,
                &[limit_reg, candidate.induction_variable, remaining_register],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let cmp_rem = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(wide_step),
                },
                keys.compare_i64_immediate,
                &[remaining_register],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            let branch_rem = build_instruction(
                &mut next_instruction_id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            new_blocks.push(SelectedBlock {
                id: rem_block_id,
                origin: header_origin,
                instructions: vec![subtraction_instruction, cmp_rem],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_rem,
                    when_less: edge_to(guard_exit_target),
                    when_not_less: edge_to(wide_body_id),
                },
            });
        }
    }

    new_blocks.push(wide_body_block);

    // 4. Optional `reduction_combine` block: merge `acc = op(acc, acc_odd)` once
    //    before falling into `candidate.header_block` (exact 0..1 odd tail).
    if let Some(combine_id) = reduction_combine_id {
        let mut combine_insts = Vec::with_capacity(odd_acc_pairs.len());
        for &(reduction, odd_acc) in &odd_acc_pairs {
            let combine_kind = match reduction.op {
                CertifiedReductionOp::WrappingAddI64 => SelectedInstructionKind::WrappingAddI64,
                CertifiedReductionOp::WrappingMultiplyI64 => {
                    SelectedInstructionKind::WrappingMultiplyI64
                }
                CertifiedReductionOp::BitwiseXorI64 => SelectedInstructionKind::BitwiseXorI64,
                CertifiedReductionOp::BitwiseOrI64 => SelectedInstructionKind::BitwiseOrI64,
                CertifiedReductionOp::BitwiseAndI64 => SelectedInstructionKind::BitwiseAndI64,
            };
            let combine_instruction = build_instruction(
                &mut next_instruction_id,
                combine_kind,
                reduction.constraint,
                &[reduction.accumulator, odd_acc, reduction.accumulator],
                environment,
                SelectedInstructionProvenance::default(),
            )?;
            combine_insts.push(combine_instruction);
        }
        let combine_jump = build_instruction(
            &mut next_instruction_id,
            SelectedInstructionKind::Jump,
            keys.jump,
            &[],
            environment,
            SelectedInstructionProvenance::default(),
        )?;
        new_blocks.push(SelectedBlock {
            id: combine_id,
            origin: header_origin,
            instructions: combine_insts,
            terminator: SelectedTerminator::Jump {
                instruction: combine_jump,
                successor: edge_to(candidate.header_block),
            },
        });
    }

    // Retarget preheader jump to `entry_target` (`reduction_init` or `wide_guard`).
    if let SelectedTerminator::Jump { successor, .. } =
        &mut function.blocks[preheader_index].terminator
    {
        successor.block = entry_target;
    }
    candidate
        .header_setup
        .emit(function, preheader_index, header_index);

    if !wide_memory_accesses.is_empty() {
        std::sync::Arc::make_mut(&mut function.contracts)
            .memory_accesses
            .extend(wide_memory_accesses);
    }

    for block in new_blocks {
        function.blocks.push(block);
    }

    Some(())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedBlock, SelectedBlockId,
        SelectedBlockOrigin, SelectedBlocks, SelectedFunction, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedInvariantScratch, SelectedOperand,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin, verify_selected_function_invariants_with_scratch,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType,
        StructuralTypeId, ValueId,
    };
    use target::NativeTarget;
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
        TerminalPsiProvenance,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    use super::*;

    fn inst(
        id: u32,
        kind: SelectedInstructionKind,
        constraint: RegisterConstraintKey,
        virtual_registers: &[VirtualRegisterId],
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> SelectedInstruction {
        let row = environment.constraint(constraint).expect("constraint row");
        let operands = row
            .operands
            .iter()
            .zip(virtual_registers.iter().copied())
            .enumerate()
            .map(|(index, (row_operand, vreg))| SelectedOperand {
                operand: index as u16,
                virtual_register: vreg,
                access: row_operand.access,
                class: row_operand.class,
                fixed_view: row_operand.fixed_view,
                tied_to: row_operand.tied_to,
                early_clobber: row_operand.early_clobber,
            })
            .collect();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn make_structural_param(
        place_id: u64,
        position: u32,
        access: StructuralAccess,
        ty_id: u64,
    ) -> LegalizedCallUnitParameter {
        let place = PlaceId::new(place_id).unwrap();
        let structural_type = StructuralTypeId::new(ty_id).unwrap();
        let shape = calling_conventions::ValueShape::for_integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )
        .unwrap();
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            target: TargetStructuralParameter {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: std::sync::Arc::from([]),
                shape,
                placement: calling_conventions::ValuePlacement {
                    shape,
                    locations: Vec::new(),
                },
            },
        }
    }

    fn disjoint_contract() -> LegalizedStructuralContract {
        LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: std::sync::Arc::from([
                make_structural_param(1, 0, StructuralAccess::MutableBorrow, 1),
                make_structural_param(2, 1, StructuralAccess::SharedBorrow, 2),
            ]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }
    }

    #[test]
    fn certified_integer_reduction_splits_into_two_independent_accumulators_and_combines() {
        use operation_evidence::value_ranges::ValueRange;
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
        let u64_ty = u64_scalar_type();

        let source_pointer = VirtualRegisterId(0);
        let limit_register = VirtualRegisterId(1);
        let iv_reg = VirtualRegisterId(2);
        let acc_register = VirtualRegisterId(3);
        let element_register = VirtualRegisterId(4);

        let make_vreg = |id: VirtualRegisterId, origin| VirtualRegister {
            id,
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let virtual_registers = vec![
            make_vreg(
                source_pointer,
                VirtualRegisterOrigin::StructuralParameter {
                    place: PlaceId::new(2).unwrap(),
                    parameter_index: 0,
                },
            ),
            make_vreg(
                limit_register,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 1,
                },
            ),
            make_vreg(
                iv_reg,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
            ),
            make_vreg(
                acc_register,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
            ),
            make_vreg(
                element_register,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 2,
                },
            ),
        ];

        let edge = |target: u32| SelectedSuccessor {
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            psi_edge: Some(EdgeId::new(1).unwrap()),
            role: SelectedSuccessorRole::Semantic,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let preheader = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                    },
                    keys.materialize_i64,
                    &[iv_reg],
                    &environment,
                ),
                inst(
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                    },
                    keys.materialize_i64,
                    &[acc_register],
                    &environment,
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: inst(
                    2,
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    &[],
                    &environment,
                ),
                successor: edge(1),
            },
        };
        let header = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![inst(
                3,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[iv_reg, limit_register],
                &environment,
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: inst(
                    4,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    &[],
                    &environment,
                ),
                when_less: edge(2),
                when_not_less: edge(3),
            },
        };
        let body = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                inst(
                    5,
                    SelectedInstructionKind::LoadIndexed {
                        byte_offset: 0,
                        byte_size: 8,
                        scale: 8,
                        signed: false,
                    },
                    keys.load_indexed.unwrap(),
                    &[source_pointer, iv_reg, element_register],
                    &environment,
                ),
                inst(
                    6,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    &[acc_register, element_register, acc_register],
                    &environment,
                ),
                inst(
                    7,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                    keys.add_i64_immediate,
                    &[iv_reg, iv_reg],
                    &environment,
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: inst(
                    8,
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    &[],
                    &environment,
                ),
                successor: edge(1),
            },
        };
        let exit = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: inst(
                    9,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                    &environment,
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let mut function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![preheader, header, body, exit]),
        };

        let base = ValueRange::new(0, 64).unwrap();
        let header_limit = ValueRange::new(0, 32).unwrap();
        let positive_limit = ValueRange::new(1, 32).unwrap();
        let mut ranges = Some(Arc::new(SelectedValueRanges {
            register_ranges: Arc::from([(limit_register, base)]),
            block_offsets: Arc::from([0, 0, 1, 2, 2]),
            block_entries: Arc::from([
                (limit_register, header_limit),
                (limit_register, positive_limit),
            ]),
        }));
        let report = optimize_function_scalar_loops(&mut function, None, &environment, &mut ranges);
        let ranges = ranges.unwrap();
        selected_instructions::verify_selected_function_value_ranges(&function, &ranges).unwrap();
        // The new epilogue reaches the old header. The old body still only
        // executes through the original header's successful comparison.
        assert_eq!(
            ranges.range_at_block(limit_register, SelectedBlockId(1)),
            Some(base)
        );
        assert_eq!(
            ranges.range_at_block(limit_register, SelectedBlockId(2)),
            Some(positive_limit)
        );
        assert_eq!(report.certified_reduction_loops, 1);
        assert_eq!(report.interleaved_scalar_loops, 0);
        assert_eq!(report.sequentially_duplicated_loops, 0);

        // Expect: 1 original WrappingAddI64 (cleanup tail) + 2 in wide_body + 1 epilogue combine = 4.
        let add_count = function
            .instructions()
            .filter(|row| row.kind == SelectedInstructionKind::WrappingAddI64)
            .count();
        assert_eq!(add_count, 4);

        // Verify distinct accumulator vregs exist in the steady-state wide body.
        let distinct_add_dsts: Vec<VirtualRegisterId> = function
            .instructions()
            .filter(|row| row.kind == SelectedInstructionKind::WrappingAddI64)
            .map(|row| row.operands[2].virtual_register)
            .collect();
        assert!(distinct_add_dsts.iter().any(|&dst| dst != acc_register));

        let mut scratch = SelectedInvariantScratch::default();
        verify_selected_function_invariants_with_scratch(&function, &mut scratch)
            .expect("certified reduction split must satisfy selected-function invariants");
    }

    #[test]
    fn ieee754_float_reduction_preserves_strict_order_via_sequential_duplication() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
        let f64_add_key = keys.ieee_float_directed_binary.unwrap();
        let f64_class = environment.constraint(f64_add_key).unwrap().operands[0].class;
        let u64_ty = u64_scalar_type();
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

        let limit_register = VirtualRegisterId(0);
        let iv_reg = VirtualRegisterId(1);
        let acc_f64 = VirtualRegisterId(2);
        let delta_f64 = VirtualRegisterId(3);

        let virtual_registers = vec![
            VirtualRegister {
                id: limit_register,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: iv_reg,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: acc_f64,
                scalar_type: f64_ty,
                class: f64_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: delta_f64,
                scalar_type: f64_ty,
                class: f64_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let edge = |target: u32| SelectedSuccessor {
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            psi_edge: Some(EdgeId::new(1).unwrap()),
            role: SelectedSuccessorRole::Semantic,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let f64_add_kind = SelectedInstructionKind::NearestIeeeFloatArithmetic {
            form: IeeeFloatArithmeticForm {
                format: IeeeFloatFormat::Binary64,
                operation: IeeeFloatArithmeticOperation::Add,
            },
        };

        let preheader = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                },
                keys.materialize_i64,
                &[iv_reg],
                &environment,
            )],
            terminator: SelectedTerminator::Jump {
                instruction: inst(
                    1,
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    &[],
                    &environment,
                ),
                successor: edge(1),
            },
        };
        let header = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![inst(
                2,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                &[iv_reg, limit_register],
                &environment,
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: inst(
                    3,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    &[],
                    &environment,
                ),
                when_less: edge(2),
                when_not_less: edge(3),
            },
        };
        let body = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                inst(
                    4,
                    f64_add_kind,
                    f64_add_key,
                    &[acc_f64, delta_f64, acc_f64],
                    &environment,
                ),
                inst(
                    5,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                    keys.add_i64_immediate,
                    &[iv_reg, iv_reg],
                    &environment,
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: inst(
                    6,
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    &[],
                    &environment,
                ),
                successor: edge(1),
            },
        };
        let exit = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: inst(
                    7,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                    &environment,
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let mut function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![preheader, header, body, exit]),
        };

        let report = optimize_function_scalar_loops(&mut function, None, &environment, &mut None);
        assert_eq!(report.certified_reduction_loops, 0);
        assert_eq!(report.sequentially_duplicated_loops, 1);

        // Every f64 add MUST still target `acc_f64` directly (zero splitting/reassociation!).
        let f64_adds: Vec<_> = function
            .instructions()
            .filter(|row| row.kind == f64_add_kind)
            .collect();
        assert_eq!(f64_adds.len(), 3); // 1 cleanup tail + 2 sequential in wide body
        assert!(
            f64_adds
                .iter()
                .all(|row| row.operands[0].virtual_register == acc_f64
                    && row.operands[2].virtual_register == acc_f64)
        );

        let mut scratch = SelectedInvariantScratch::default();
        verify_selected_function_invariants_with_scratch(&function, &mut scratch)
            .expect("sequentially duplicated IEEE-754 loop must satisfy invariants");
    }

    fn scalar_copy_loop(environment: &ValidatedTargetRegisterEnvironment) -> SelectedFunction {
        let keys = environment.selected_keys();
        let contract = disjoint_contract();
        let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
        let u64_ty = u64_scalar_type();

        let destination_pointer = VirtualRegisterId(0);
        let source_pointer = VirtualRegisterId(1);
        let limit_register = VirtualRegisterId(2);
        let iv_reg = VirtualRegisterId(3);
        let temporary_register = VirtualRegisterId(4);

        let make_vreg = |id: VirtualRegisterId, origin| VirtualRegister {
            id,
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let virtual_registers = vec![
            make_vreg(
                destination_pointer,
                VirtualRegisterOrigin::StructuralParameter {
                    place: PlaceId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            make_vreg(
                source_pointer,
                VirtualRegisterOrigin::StructuralParameter {
                    place: PlaceId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            make_vreg(
                limit_register,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 2,
                },
            ),
            make_vreg(
                iv_reg,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
            ),
            make_vreg(
                temporary_register,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 2,
                },
            ),
        ];

        let edge = |target: u32| SelectedSuccessor {
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            psi_edge: Some(EdgeId::new(1).unwrap()),
            role: SelectedSuccessorRole::Semantic,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: Some(contract),
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                        },
                        keys.materialize_i64,
                        &[iv_reg],
                        environment,
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: inst(
                            1,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            &[],
                            environment,
                        ),
                        successor: edge(1),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![inst(
                        2,
                        SelectedInstructionKind::CompareI64,
                        keys.compare_i64,
                        &[iv_reg, limit_register],
                        environment,
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            &[],
                            environment,
                        ),
                        when_less: edge(2),
                        when_not_less: edge(3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![
                        inst(
                            4,
                            SelectedInstructionKind::LoadIndexed {
                                byte_offset: 0,
                                byte_size: 8,
                                scale: 8,
                                signed: false,
                            },
                            keys.load_indexed.unwrap(),
                            &[source_pointer, iv_reg, temporary_register],
                            environment,
                        ),
                        inst(
                            5,
                            SelectedInstructionKind::StoreIndexed {
                                byte_offset: 0,
                                byte_size: 8,
                                scale: 8,
                            },
                            keys.store_indexed.unwrap(),
                            &[destination_pointer, iv_reg, temporary_register],
                            environment,
                        ),
                        inst(
                            6,
                            SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                            keys.add_i64_immediate,
                            &[iv_reg, iv_reg],
                            environment,
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: inst(
                            7,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            &[],
                            environment,
                        ),
                        successor: edge(1),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: inst(
                            8,
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            &[],
                            environment,
                        ),
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ]),
        }
    }

    #[test]
    fn scalar_loop_hoists_a_bound_from_a_two_instruction_header() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let mut function = scalar_copy_loop(&environment);
        super::super::tests::extend_header_bound(&mut function, &environment);
        let contract = disjoint_contract();

        let mut varying_bound = function.clone();
        let index = varying_bound.blocks[1].instructions[1].operands[0].virtual_register;
        varying_bound.blocks[1].instructions[0].operands[0].virtual_register = index;
        let original = varying_bound.clone();
        let report = optimize_function_scalar_loops(
            &mut varying_bound,
            Some(&contract),
            &environment,
            &mut None,
        );
        assert_eq!(report.total_rewritten(), 0);
        assert_eq!(varying_bound, original);

        let mut early_step = function.clone();
        early_step.blocks[2].instructions.swap(1, 2);
        let original = early_step.clone();
        let report = optimize_function_scalar_loops(
            &mut early_step,
            Some(&contract),
            &environment,
            &mut None,
        );
        assert_eq!(report.total_rewritten(), 0);
        assert_eq!(early_step, original);

        let report =
            optimize_function_scalar_loops(&mut function, Some(&contract), &environment, &mut None);
        assert_eq!(report.interleaved_scalar_loops, 1);
        assert_eq!(
            function.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::ZeroExtendU32
        );
        assert_eq!(function.blocks[1].instructions.len(), 1);
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::default(),
        )
        .unwrap();
    }

    #[test]
    fn independent_scalar_copy_loop_interleaves_when_disjoint_and_refuses_when_unproved() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let contract = disjoint_contract();
        let base_function = scalar_copy_loop(&environment);

        // Without Stage-03 disjointness proof -> fail-closed (KeepScalar).
        let mut unproved = base_function.clone();
        let unproved_report =
            optimize_function_scalar_loops(&mut unproved, None, &environment, &mut None);
        assert_eq!(unproved_report.total_rewritten(), 0);
        assert_eq!(unproved, base_function);

        // With Stage-03 disjointness proof -> IndependentInterleave2 + invariants pass.
        let mut disjoint = base_function;
        let disjoint_report =
            optimize_function_scalar_loops(&mut disjoint, Some(&contract), &environment, &mut None);
        assert_eq!(disjoint_report.interleaved_scalar_loops, 1);

        let mut scratch = SelectedInvariantScratch::default();
        verify_selected_function_invariants_with_scratch(&disjoint, &mut scratch)
            .expect("interleaved scalar copy loop must satisfy invariants");
    }

    #[test]
    fn tiny_unroll_coordinator_defers_widenable_vector_loop_but_allows_scalar_loop() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment.constraint(keys.add_i64).unwrap().operands[0].class;
        let load128_key = keys.packed_load32_indexed.unwrap();
        let store128_key = keys.packed_store32_indexed.unwrap();
        let vec_class = environment.constraint(load128_key).unwrap().operands[2].class;
        let u64_ty = u64_scalar_type();
        let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

        let destination_pointer = VirtualRegisterId(0);
        let source_pointer = VirtualRegisterId(1);
        let iv_reg = VirtualRegisterId(2);
        let vec_a = VirtualRegisterId(3);
        let vec_b = VirtualRegisterId(4);

        let edge = |target: u32| SelectedSuccessor {
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            psi_edge: Some(EdgeId::new(1).unwrap()),
            role: SelectedSuccessorRole::Semantic,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let make_fn = |body_insts: Vec<SelectedInstruction>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: destination_pointer,
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place: PlaceId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: source_pointer,
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place: PlaceId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: iv_reg,
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: vec_a,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: vec_b,
                        scalar_type: u128_ty,
                        class: vec_class,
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
                instructions: body_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: inst(
                        10,
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        &[],
                        &environment,
                    ),
                    successor: edge(0),
                },
            }]),
        };

        let vector_fn = make_fn(vec![
            inst(
                1,
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: 4,
                },
                load128_key,
                &[source_pointer, iv_reg, vec_a],
                &environment,
            ),
            inst(
                2,
                SelectedInstructionKind::PackedAddF32x4Reg,
                keys.packed_add_f32x4_reg.unwrap(),
                &[vec_a, vec_a, vec_b],
                &environment,
            ),
            inst(
                3,
                SelectedInstructionKind::PackedStore128Indexed {
                    byte_offset: 0,
                    scale: 4,
                },
                store128_key,
                &[destination_pointer, iv_reg, vec_b],
                &environment,
            ),
            inst(
                4,
                SelectedInstructionKind::WrappingAddI64Immediate { offset: 4 },
                keys.add_i64_immediate,
                &[iv_reg, iv_reg],
                &environment,
            ),
        ]);
        assert!(should_defer_tiny_unroll_to_loop_optimization(
            &vector_fn,
            &[0],
            4,
            &environment,
        ));

        let scalar_fn = make_fn(vec![inst(
            4,
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
            keys.add_i64_immediate,
            &[iv_reg, iv_reg],
            &environment,
        )]);
        assert!(!should_defer_tiny_unroll_to_loop_optimization(
            &scalar_fn,
            &[0],
            4,
            &environment,
        ));
    }

    #[test]
    fn empirical_pgo_skips_cold_scalar_loop_and_rewrites_hot_scalar_loop() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let base_function = scalar_copy_loop(&environment);
        let contract = disjoint_contract();
        let machine_id = base_function.machine.get();
        let header_id = base_function.blocks[1].id.0;
        let body_id = base_function.blocks[2].id.0;
        let exit_id = base_function.blocks[3].id.0;

        let cold_pgo = optimization_core::PgoProfile::parse(&format!(
            "{machine_id} 0 {header_id} 10000\n{machine_id} {header_id} {exit_id} 9999\n{machine_id} {header_id} {body_id} 1\n{machine_id} {body_id} {header_id} 1\n"
        ))
        .unwrap();
        let cold_hotness =
            selected_instruction_analyses::BlockHotness::analyze(&base_function, Some(&cold_pgo));
        assert!(cold_hotness.is_cold(2));
        let mut cold_fn = base_function.clone();
        let cold_report = optimize_function_scalar_loops_with_profile(
            &mut cold_fn,
            Some(&contract),
            &environment,
            &mut None,
            Some(&cold_hotness),
            Some(
                selected_instruction_analyses::simd_cost::SimdProfile::for_microarch(
                    target::MicroarchProfile::X86_64Zen4,
                ),
            ),
        );
        assert_eq!(cold_report.total_rewritten(), 0);

        let hot_pgo = optimization_core::PgoProfile::parse(&format!(
            "{machine_id} 0 {header_id} 100\n{machine_id} {header_id} {body_id} 50000\n{machine_id} {body_id} {header_id} 50000\n{machine_id} {header_id} {exit_id} 100\n"
        ))
        .unwrap();
        let hot_hotness =
            selected_instruction_analyses::BlockHotness::analyze(&base_function, Some(&hot_pgo));
        assert!(hot_hotness.is_hot(2));
        let mut hot_fn = base_function;
        let hot_report = optimize_function_scalar_loops_with_profile(
            &mut hot_fn,
            Some(&contract),
            &environment,
            &mut None,
            Some(&hot_hotness),
            Some(
                selected_instruction_analyses::simd_cost::SimdProfile::for_microarch(
                    target::MicroarchProfile::X86_64Zen4,
                ),
            ),
        );
        assert_eq!(hot_report.interleaved_scalar_loops, 1);
    }
}
