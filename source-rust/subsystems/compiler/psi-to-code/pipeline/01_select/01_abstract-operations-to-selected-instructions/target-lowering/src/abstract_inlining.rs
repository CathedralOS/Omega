#![deny(clippy::wildcard_enum_match_arm)]

// Target-neutral bottom-up acyclic call inlining over `AbstractOperationPlan`.
//
// Runs BEFORE target lowering and Stage 01 instruction selection so all
// backends (x86-64, AArch64, RISC-V, Wasm) share one inliner, `@write` /
// `@mutable` / `@T` structural parameters substitute directly onto caller
// places with zero temporary stack slots, and Stage 04 (`LegalizedOperationPlan`)
// and Stage 06 (`SelectedInstructionPlan`) observe the exact same inlined CFG.

use crate::target_lowering::dense_id_map::DenseIdMap;

use abstract_operations::{
    AbstractAtomicEvent, AbstractBlock, AbstractBoundaryResult, AbstractCallTarget,
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractOperationPlan,
    AbstractParameter, AbstractResult, AbstractStructuralBinding, AbstractStructuralCallResult,
    AbstractStructuralCaseSuccessor, AbstractSuccessor, AtomicResidencyEdge, AtomicResidencySource,
    InlinedBlockOrigin, InlinedEdgeOrigin, InlinedObligationOrigin, InlinedOperationOrigin,
    StructuralCopyPath, StructuralWindowRoot, ValueBinding, compute_function_place_facts,
};
use optimization_core::{Optimization, OptimizationSelections};
use optimization_unit::PsiOptimizationUnit;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, EdgeId, MachineId, ObligationId, OperationId, PlaceId,
    ScalarType, StructuralTypeId, ValueId,
};
use std::cell::{Cell, RefCell};
use terminal_psi::control_flow::ByteSequenceOperand;
use terminal_psi::{
    ElementViewRegion, RecordFieldInitializer, RecordFieldValue, RegisterAccessEvent,
    StructuralAccess, StructuralArgument, StructuralFieldType, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalAffineCleanupAction, TrappingIntegerOperation,
};
use verified_optimization_input::AdmittedLoweringFacts;

const SIMD_LEAF_MAX_OPS: usize = 256;
const SIMD_LEAF_MAX_BLOCKS: usize = 20;
const TINY_WRAPPER_MAX_OPS: usize = 16;
const LOOP_CALLEE_MAX_OPS: usize = 160;
const LOOP_CALLEE_MAX_BLOCKS: usize = 24;
const GENERAL_CALLEE_MAX_OPS: usize = 180;
const GENERAL_CALLEE_MAX_BLOCKS: usize = 32;
const SINGLE_SITE_CALLEE_MAX_OPS: usize = 480;
const SINGLE_SITE_CALLEE_MAX_BLOCKS: usize = 64;
const CALLER_MAX_OPS: usize = 8192;
const SMALL_LEAF_CALLER_MAX_OPS: usize = 32768;
/// Refuse to inline any callee whose non-parameter local places total more than
/// 4 KiB so cold fallback buffers never hoist giant stack probes into hot callers.
const MAX_INLINED_CALLEE_FRAME_BYTES: u64 = 4096;
const MAX_INLINED_CALLEE_LOCAL_BYTES: u64 = 4096;
const MAX_REPEATED_INLINE_LOCAL_BYTES: u64 = 512;
const MAX_CALLER_LOCAL_BYTES: u64 = 8192;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InlineMode {
    Off,
    SimdLeavesOnly,
    FullAcyclic,
}

#[derive(Debug, Clone, Copy, Default)]
struct CalleeInlineFacts {
    op_count: Option<usize>,
    local_frame_bytes: Option<u64>,
    is_simd_or_bitop: Option<bool>,
    has_cfg_loop: Option<bool>,
    local_bytes: Option<u64>,
    sound: Option<bool>,
}

impl CalleeInlineFacts {
    fn op_count(&mut self, callee: &AbstractFunction) -> usize {
        *self
            .op_count
            .get_or_insert_with(|| function_op_count(callee))
    }

    fn local_frame_bytes(&mut self, callee: &AbstractFunction) -> u64 {
        *self
            .local_frame_bytes
            .get_or_insert_with(|| callee_local_frame_bytes(callee))
    }

    fn is_simd_or_bitop(&mut self, callee: &AbstractFunction) -> bool {
        *self
            .is_simd_or_bitop
            .get_or_insert_with(|| is_simd_or_bitop_function(callee))
    }

    fn has_cfg_loop(&mut self, callee: &AbstractFunction) -> bool {
        *self
            .has_cfg_loop
            .get_or_insert_with(|| function_has_cfg_loop(callee))
    }

    fn local_bytes(&mut self, callee: &AbstractFunction) -> u64 {
        *self
            .local_bytes
            .get_or_insert_with(|| callee_non_vector_local_bytes(callee))
    }

    fn within_budget(
        &mut self,
        callee: &AbstractFunction,
        call_sites: usize,
        mode: InlineMode,
        caller_ops: usize,
        caller_local_bytes: u64,
    ) -> bool {
        let ops = self.op_count(callee);
        let blocks = callee.blocks.len();
        if caller_ops + ops > SMALL_LEAF_CALLER_MAX_OPS {
            return false;
        }
        if mode == InlineMode::Off {
            return false;
        }
        if self.local_frame_bytes(callee) > MAX_INLINED_CALLEE_FRAME_BYTES {
            return false;
        }
        let local_bytes = self.local_bytes(callee);
        let max_local_bytes = if call_sites <= 1 {
            MAX_INLINED_CALLEE_LOCAL_BYTES
        } else {
            MAX_REPEATED_INLINE_LOCAL_BYTES
        };
        if local_bytes > max_local_bytes {
            return false;
        }
        if local_bytes > 0
            && caller_local_bytes.saturating_add(local_bytes) > MAX_CALLER_LOCAL_BYTES
        {
            return false;
        }
        let is_small_simd_leaf = ops <= SIMD_LEAF_MAX_OPS
            && blocks <= SIMD_LEAF_MAX_BLOCKS
            && local_bytes <= 256
            && !self.has_cfg_loop(callee)
            && self.is_simd_or_bitop(callee);
        let is_tiny_wrapper = blocks <= 4
            && ops <= TINY_WRAPPER_MAX_OPS
            && local_bytes == 0
            && !self.has_cfg_loop(callee);
        match mode {
            InlineMode::Off => false,
            InlineMode::SimdLeavesOnly => is_small_simd_leaf,
            InlineMode::FullAcyclic => {
                if is_small_simd_leaf || is_tiny_wrapper {
                    return true;
                }
                if caller_ops + ops > CALLER_MAX_OPS {
                    return false;
                }
                if self.has_cfg_loop(callee) {
                    return ops <= LOOP_CALLEE_MAX_OPS
                        && blocks <= LOOP_CALLEE_MAX_BLOCKS
                        && local_bytes <= 256;
                }
                if call_sites <= 1
                    && ops <= SINGLE_SITE_CALLEE_MAX_OPS
                    && blocks <= SINGLE_SITE_CALLEE_MAX_BLOCKS
                {
                    return true;
                }
                ops <= GENERAL_CALLEE_MAX_OPS && blocks <= GENERAL_CALLEE_MAX_BLOCKS
            }
        }
    }

    fn is_sound(
        &mut self,
        callee: &AbstractFunction,
        lowering_facts: &AdmittedLoweringFacts,
        excluded_machines: &DenseIdMap<MachineId, ()>,
    ) -> bool {
        *self.sound.get_or_insert_with(|| {
            !excluded_machines.contains_key(&callee.machine)
                && callee_is_sound_to_inline(callee, lowering_facts)
        })
    }
}

pub(crate) fn inline_acyclic_calls(
    plan: &mut AbstractOperationPlan,
    unit: &mut PsiOptimizationUnit,
    lowering_facts: &AdmittedLoweringFacts,
    target: target::NativeTarget,
    selections: &OptimizationSelections,
    take_blocks: bool,
) -> Result<Vec<MachineId>, optimization_unit::OptimizationUnitBuildError> {
    let mode = if selections.contains(Optimization::SelectedAcyclicCallInlining) {
        InlineMode::FullAcyclic
    } else if selections.contains(Optimization::SelectedPackedVectorPromotion) {
        InlineMode::SimdLeavesOnly
    } else {
        InlineMode::Off
    };
    if mode == InlineMode::Off || plan.functions.len() < 2 {
        if take_blocks {
            optimization_unit::refresh_functions_after_abstract_inlining_taking(unit, plan, &[])?;
        }
        return Ok(Vec::new());
    }

    let machine_count = plan.functions.len();
    let mut machine_index: DenseIdMap<MachineId, usize> = DenseIdMap::new();
    for (index, function) in plan.functions.iter().enumerate() {
        machine_index.insert(function.machine, index);
    }

    // Index crypto-round and installed-interrupt machines once so callee
    // soundness checks stay O(1) instead of rescanning the full module per site.
    let mut excluded_machines: DenseIdMap<MachineId, ()> = DenseIdMap::new();
    for machine in &lowering_facts.module().machines {
        if machine
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.crypto_round)
            .is_some()
        {
            excluded_machines.insert(machine.id, ());
        }
    }
    for entry in lowering_facts.installed_interrupts().entries() {
        excluded_machines.insert(entry.machine, ());
    }

    // Fold target-impossible CPU feature probes (e.g. x86-64 AVX2 probes when
    // targeting AArch64) and prune the resulting dead branches before computing
    // call graphs, callee op counts, and inlining budgets.
    let mut modified_machines: Vec<MachineId> = Vec::new();
    {
        let structural_types = plan.structural_types.as_slice();
        for function in &mut plan.functions {
            if lowering_facts
                .assembly_call_plan(function.machine)
                .is_some()
                || excluded_machines.contains_key(&function.machine)
            {
                continue;
            }
            if fold_impossible_cpu_feature_probes(function, target, structural_types) {
                modified_machines.push(function.machine);
            }
        }
    }

    // Build direct call graph and per-callee call-site counts.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); machine_count];
    let mut call_site_counts: Vec<usize> = vec![0; machine_count];
    for (caller_idx, function) in plan.functions.iter().enumerate() {
        for block in &function.blocks {
            for operation in &block.operations {
                if let Some(callee_machine) = direct_callee_machine(operation)
                    && let Some(&callee_idx) = machine_index.get(&callee_machine)
                {
                    if !edges[caller_idx].contains(&callee_idx) {
                        edges[caller_idx].push(callee_idx);
                    }
                    call_site_counts[callee_idx] += 1;
                }
            }
        }
    }

    // Tarjan SCC: emits components in reverse topological order (callees before callers!).
    let (sccs, is_cyclic) = tarjan_sccs(machine_count, &edges);
    let mut scc_of = vec![0usize; machine_count];
    for (scc_idx, component) in sccs.iter().enumerate() {
        for &member in component {
            scc_of[member] = scc_idx;
        }
    }
    let mut scc_height = vec![0usize; sccs.len()];
    for (scc_idx, component) in sccs.iter().enumerate() {
        let mut max_child_height: Option<usize> = None;
        for &member in component {
            for &callee_idx in &edges[member] {
                let callee_scc = scc_of[callee_idx];
                if callee_scc != scc_idx {
                    max_child_height = Some(
                        max_child_height
                            .map_or(scc_height[callee_scc], |h| h.max(scc_height[callee_scc])),
                    );
                }
            }
        }
        scc_height[scc_idx] = max_child_height.map_or(0, |h| h + 1);
    }
    let max_height = scc_height.iter().copied().max().unwrap_or(0);
    let mut waves: Vec<Vec<usize>> = vec![Vec::new(); max_height + 1];
    for component in &sccs {
        for &member in component {
            waves[scc_height[scc_of[member]]].push(member);
        }
    }

    let structural_types = plan.structural_types.as_slice();
    let mut callee_facts: Vec<CalleeInlineFacts> =
        vec![CalleeInlineFacts::default(); machine_count];
    let mut slots: Vec<Option<AbstractFunction>> = plan.functions.drain(..).map(Some).collect();

    let inline_one_caller = |caller_idx: usize,
                             caller: &mut AbstractFunction,
                             read_slots: &[Option<AbstractFunction>],
                             read_facts: &[CalleeInlineFacts]|
     -> Option<CalleeInlineFacts> {
        let caller_machine = caller.machine;
        if lowering_facts.assembly_call_plan(caller_machine).is_some() {
            return None;
        }
        let has_eligible_callee = edges[caller_idx].iter().any(|&callee_idx| {
            callee_idx != caller_idx
                && !is_cyclic[callee_idx]
                && read_slots[callee_idx].as_ref().is_some_and(|callee| {
                    let facts = read_facts[callee_idx];
                    if facts.sound == Some(false) {
                        return false;
                    }
                    if facts
                        .local_frame_bytes
                        .is_some_and(|bytes| bytes > MAX_INLINED_CALLEE_FRAME_BYTES)
                    {
                        return false;
                    }
                    let ops = facts.op_count.unwrap_or(0);
                    let blocks = callee.blocks.len();
                    ops <= SINGLE_SITE_CALLEE_MAX_OPS && blocks <= SINGLE_SITE_CALLEE_MAX_BLOCKS
                })
        });
        if !has_eligible_callee {
            return None;
        }
        let mut caller_ops = function_op_count(caller);
        if caller_ops > SMALL_LEAF_CALLER_MAX_OPS {
            return None;
        }
        let mut caller_local_bytes = callee_non_vector_local_bytes(caller);
        let mut changed = false;
        let mut guard_rounds = 0usize;
        let mut cursor_block = 0usize;
        let mut cursor_op = 0usize;
        let mut id_allocator: Option<IdAllocator> = None;
        let mut caller_roots: Option<DenseIdMap<PlaceId, StructuralWindowRoot>> = None;
        loop {
            guard_rounds += 1;
            if guard_rounds > 2048 || caller_ops > SMALL_LEAF_CALLER_MAX_OPS {
                break;
            }
            let next_site = find_next_inline_site(
                caller,
                read_slots,
                caller_idx,
                &machine_index,
                &is_cyclic,
                &call_site_counts,
                read_facts,
                &excluded_machines,
                lowering_facts,
                structural_types,
                mode,
                caller_ops,
                caller_local_bytes,
                cursor_block,
                cursor_op,
                &mut caller_roots,
            );
            let Some((block_idx, op_idx, callee_idx)) = next_site else {
                break;
            };
            let Some(callee_ref) = read_slots[callee_idx].as_ref() else {
                break;
            };
            let callee_local_bytes = read_facts[callee_idx]
                .local_bytes
                .unwrap_or_else(|| callee_non_vector_local_bytes(callee_ref));
            let alloc = id_allocator.get_or_insert_with(|| IdAllocator::from_function(caller));
            let roots_ref = caller_roots
                .as_mut()
                .expect("caller roots initialized before inline_call_site");
            if let Some(op_delta) = inline_call_site(
                caller,
                block_idx,
                op_idx,
                callee_ref,
                roots_ref,
                structural_types,
                alloc,
            ) {
                changed = true;
                cursor_block = block_idx;
                cursor_op = op_idx;
                caller_ops = (caller_ops as isize + op_delta).max(0) as usize;
                caller_local_bytes = caller_local_bytes.saturating_add(callee_local_bytes);
            } else {
                break;
            }
        }
        if !changed {
            return None;
        }
        fold_impossible_cpu_feature_probes(caller, target, structural_types);
        merge_trivial_jump_blocks(caller);
        if caller.blocks.len() > 1 && !caller.blocks.is_sorted_by_key(|block| block.block) {
            caller.blocks.sort_by_key(|block| block.block);
        }
        caller.inlined_origins.sort_and_dedup();
        caller.place_facts = compute_function_place_facts(caller, structural_types);
        let ops = function_op_count(caller);
        let is_simd = is_simd_or_bitop_function(caller);
        let has_loop = function_has_cfg_loop(caller);
        let local_bytes = callee_non_vector_local_bytes(caller);
        let sound = !excluded_machines.contains_key(&caller.machine)
            && callee_is_sound_to_inline(caller, lowering_facts);
        let frame_bytes = callee_local_frame_bytes(caller);
        Some(CalleeInlineFacts {
            op_count: Some(ops),
            local_frame_bytes: Some(frame_bytes),
            is_simd_or_bitop: Some(is_simd),
            has_cfg_loop: Some(has_loop),
            local_bytes: Some(local_bytes),
            sound: Some(sound),
        })
    };

    for wave_indices in waves {
        if wave_indices.is_empty() {
            continue;
        }
        // Precompute callee facts for all non-cyclic wave-0..h-1 targets?
        // Actually compute facts for every callee referenced by this wave
        // once before borrowing `read_slots` immutably.
        for &caller_idx in &wave_indices {
            for &callee_idx in &edges[caller_idx] {
                if callee_idx == caller_idx || is_cyclic[callee_idx] {
                    continue;
                }
                if callee_facts[callee_idx].op_count.is_some()
                    && callee_facts[callee_idx].local_frame_bytes.is_some()
                    && callee_facts[callee_idx].is_simd_or_bitop.is_some()
                    && callee_facts[callee_idx].has_cfg_loop.is_some()
                    && callee_facts[callee_idx].local_bytes.is_some()
                    && callee_facts[callee_idx].sound.is_some()
                {
                    continue;
                }
                let Some(callee) = slots[callee_idx].as_ref() else {
                    continue;
                };
                let facts = &mut callee_facts[callee_idx];
                let ops = facts.op_count(callee);
                let blocks = callee.blocks.len();
                let eligible_size =
                    ops <= SINGLE_SITE_CALLEE_MAX_OPS && blocks <= SINGLE_SITE_CALLEE_MAX_BLOCKS;
                if eligible_size {
                    let frame_bytes = facts.local_frame_bytes(callee);
                    if frame_bytes <= MAX_INLINED_CALLEE_FRAME_BYTES {
                        facts.is_simd_or_bitop(callee);
                        facts.has_cfg_loop(callee);
                        facts.local_bytes(callee);
                        facts.is_sound(callee, lowering_facts, &excluded_machines);
                    }
                }
            }
        }
        let mut wave_items: Vec<(usize, AbstractFunction)> = Vec::with_capacity(wave_indices.len());
        for caller_idx in wave_indices {
            let caller = slots[caller_idx]
                .take()
                .expect("each function exists in exactly one SCC wave");
            wave_items.push((caller_idx, caller));
        }
        let read_slots = &slots[..];
        let read_facts = &callee_facts[..];
        let wave_results: Vec<(usize, Option<CalleeInlineFacts>)> = wave_items
            .iter_mut()
            .map(|(caller_idx, caller)| {
                let updated = inline_one_caller(*caller_idx, caller, read_slots, read_facts);
                (*caller_idx, updated)
            })
            .collect();
        let mut wave_modified: Vec<MachineId> = Vec::new();
        for ((caller_idx, caller), (_, updated)) in wave_items.into_iter().zip(wave_results) {
            if let Some(facts) = updated {
                callee_facts[caller_idx] = facts;
                wave_modified.push(caller.machine);
            }
            slots[caller_idx] = Some(caller);
        }
        wave_modified.sort_unstable();
        modified_machines.extend(wave_modified);
    }

    plan.functions = slots
        .into_iter()
        .map(|slot| slot.expect("every function restored after SCC waves"))
        .collect();

    if modified_machines.is_empty() {
        if take_blocks {
            optimization_unit::refresh_functions_after_abstract_inlining_taking(unit, plan, &[])?;
        }
        return Ok(Vec::new());
    }

    if modified_machines.len() > 1 && !modified_machines.is_sorted() {
        modified_machines.sort_unstable();
    }
    modified_machines.dedup();
    if take_blocks {
        optimization_unit::refresh_functions_after_abstract_inlining_taking(
            unit,
            plan,
            &modified_machines,
        )?;
    } else {
        optimization_unit::refresh_functions_after_abstract_inlining(
            unit,
            plan,
            &modified_machines,
        )?;
    }
    Ok(modified_machines)
}

fn direct_callee_machine(operation: &AbstractOperation) -> Option<MachineId> {
    match operation {
        AbstractOperation::Call { callee, .. } => Some(*callee),
        AbstractOperation::CallStructural {
            callee: AbstractCallTarget::Machine(callee),
            ..
        } => Some(*callee),
        AbstractOperation::InvokeNoNormal { callee, .. } => Some(*callee),
        AbstractOperation::CallStructural {
            callee: AbstractCallTarget::Callable { .. },
            ..
        } => None,
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}

fn tarjan_sccs(node_count: usize, edges: &[Vec<usize>]) -> (Vec<Vec<usize>>, Vec<bool>) {
    struct State<'a> {
        edges: &'a [Vec<usize>],
        next_index: u32,
        indices: Vec<Option<u32>>,
        lowlinks: Vec<u32>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strong_connect(node: usize, state: &mut State<'_>) {
        let index = state.next_index;
        state.next_index += 1;
        state.indices[node] = Some(index);
        state.lowlinks[node] = index;
        state.stack.push(node);
        state.on_stack[node] = true;

        for &neighbor in &state.edges[node] {
            if state.indices[neighbor].is_none() {
                strong_connect(neighbor, state);
                state.lowlinks[node] = state.lowlinks[node].min(state.lowlinks[neighbor]);
            } else if state.on_stack[neighbor] {
                let neighbor_index = state.indices[neighbor].unwrap();
                state.lowlinks[node] = state.lowlinks[node].min(neighbor_index);
            }
        }

        if state.lowlinks[node] == index {
            let mut component = Vec::new();
            while let Some(member) = state.stack.pop() {
                state.on_stack[member] = false;
                component.push(member);
                if member == node {
                    break;
                }
            }
            state.sccs.push(component);
        }
    }

    let mut state = State {
        edges,
        next_index: 0,
        indices: vec![None; node_count],
        lowlinks: vec![0; node_count],
        on_stack: vec![false; node_count],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for node in 0..node_count {
        if state.indices[node].is_none() {
            strong_connect(node, &mut state);
        }
    }
    let mut is_cyclic = vec![false; node_count];
    for component in &state.sccs {
        if component.len() > 1 {
            for &member in component {
                is_cyclic[member] = true;
            }
        } else if let &[single] = component.as_slice()
            && edges[single].contains(&single)
        {
            is_cyclic[single] = true;
        }
    }
    (state.sccs, is_cyclic)
}

fn callee_non_vector_local_bytes(function: &AbstractFunction) -> u64 {
    let mut total = 0u64;
    for block in &function.blocks {
        for operation in &block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only local storage establishment ops allocate caller stack frames when inlined"
            )]
            let place = match operation {
                AbstractOperation::EstablishStructuralLocal { result, .. }
                | AbstractOperation::EstablishZeroedStructural { result, .. }
                | AbstractOperation::EstablishScalarArray { result, .. }
                | AbstractOperation::EstablishStructuralArray { result, .. } => result.place,
                _ => continue,
            };
            if let Ok(idx) = function
                .place_facts
                .binary_search_by_key(&place, |fact| fact.place)
            {
                let fact = function.place_facts[idx];
                if !fact.reg_class.is_vector() && fact.byte_size > 32 {
                    total = total.saturating_add(u64::from(fact.byte_size));
                }
            }
        }
    }
    total
}

fn function_op_count(function: &AbstractFunction) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.operations.len())
        .sum()
}

fn callee_local_frame_bytes(function: &AbstractFunction) -> u64 {
    let mut total: u64 = 0;
    for fact in &function.place_facts {
        let is_parameter = function
            .structural_parameters
            .iter()
            .any(|param| param.place == fact.place);
        if !is_parameter {
            total = total.saturating_add(u64::from(fact.byte_size));
        }
    }
    total
}

fn is_simd_or_bitop_function(function: &AbstractFunction) -> bool {
    if function
        .place_facts
        .iter()
        .any(|fact| fact.reg_class.is_vector())
    {
        return true;
    }
    for block in &function.blocks {
        for operation in &block.operations {
            if matches!(
                operation,
                AbstractOperation::PackedIntegerUnary { .. }
                    | AbstractOperation::PackedIntegerBinary { .. }
                    | AbstractOperation::PackedIntegerTernary { .. }
                    | AbstractOperation::PackedFloatUnary { .. }
                    | AbstractOperation::PackedFloatBinary { .. }
                    | AbstractOperation::PackedFloatTernary { .. }
                    | AbstractOperation::IntegerBitOp { .. }
            ) {
                return true;
            }
        }
    }
    false
}

fn callee_has_normal_return(callee: &AbstractFunction) -> bool {
    callee.blocks.iter().any(|block| {
        matches!(
            block.operations.last(),
            Some(
                AbstractOperation::Return { .. }
                    | AbstractOperation::ReturnUnit { .. }
                    | AbstractOperation::ReturnStructural { .. }
            )
        )
    })
}

fn cleanup_has_invoke_owned(actions: &[TerminalAffineCleanupAction]) -> bool {
    actions
        .iter()
        .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
}

fn block_successor_targets(block: &AbstractBlock, targets: &mut Vec<BlockId>) {
    let Some(last) = block.operations.last() else {
        return;
    };
    if let AbstractOperation::Jump { target, .. } = last {
        targets.push(*target);
    } else if let AbstractOperation::Conditional {
        when_true,
        when_false,
        ..
    } = last
    {
        targets.push(when_true.target);
        targets.push(when_false.target);
    } else if let AbstractOperation::StructuralCase { cases, .. } = last {
        for case in cases {
            targets.push(case.target);
        }
    }
}

fn function_has_cfg_loop(function: &AbstractFunction) -> bool {
    let block_count = function.blocks.len();
    if block_count == 0 {
        return false;
    }
    let mut index_by_id: DenseIdMap<BlockId, usize> = DenseIdMap::new();
    for (idx, block) in function.blocks.iter().enumerate() {
        index_by_id.insert(block.block, idx);
    }
    let mut state = vec![0u8; block_count];
    let mut targets = Vec::new();
    for start in 0..block_count {
        if state[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        targets.clear();
        block_successor_targets(&function.blocks[start], &mut targets);
        let succs: Vec<usize> = targets
            .iter()
            .filter_map(|id| index_by_id.get(id).copied())
            .collect();
        state[start] = 1;
        stack.push((start, succs, 0));
        while let Some((node, succs, cursor)) = stack.last_mut() {
            if *cursor < succs.len() {
                let next = succs[*cursor];
                *cursor += 1;
                if state[next] == 1 {
                    return true;
                }
                if state[next] == 0 {
                    targets.clear();
                    block_successor_targets(&function.blocks[next], &mut targets);
                    let next_succs: Vec<usize> = targets
                        .iter()
                        .filter_map(|id| index_by_id.get(id).copied())
                        .collect();
                    state[next] = 1;
                    stack.push((next, next_succs, 0));
                }
            } else {
                state[*node] = 2;
                stack.pop();
            }
        }
    }
    false
}

fn callee_is_sound_to_inline(
    callee: &AbstractFunction,
    lowering_facts: &AdmittedLoweringFacts,
) -> bool {
    if !callee
        .blocks
        .iter()
        .find(|block| block.block == callee.entry)
        .is_some_and(|entry| entry.parameters.is_empty() && entry.structural_parameters.is_empty())
    {
        return false;
    }
    if lowering_facts.assembly_call_plan(callee.machine).is_some() {
        return false;
    }
    if !callee.entry_claims.is_empty() || !callee.block_entry_claims.is_empty() {
        return false;
    }
    if callee.blocks.is_empty() || !callee_has_normal_return(callee) {
        return false;
    }
    for block in &callee.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::PrivilegeExit { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. } => return false,

                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. } => return false,
                    RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },

                AbstractOperation::Call {
                    suspension_crossing,
                    ..
                } => {
                    if suspension_crossing.is_some() {
                        return false;
                    }
                }
                AbstractOperation::CallStructural {
                    psi_operation,
                    suspension_crossing,
                    opening,
                    claim_transfers,
                    result,
                    ..
                } => {
                    if suspension_crossing.is_some()
                        || opening.is_some()
                        || !claim_transfers.is_empty()
                    {
                        return false;
                    }
                    if matches!(result, AbstractStructuralCallResult::Structural { .. }) {
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *psi_operation);
                        if lowering_facts
                            .call_origins_by_operation(origin_machine, origin_operation)
                            .is_some_and(|origins| !origins.is_empty())
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::InvokeNoNormal {
                    claim_transfers, ..
                } => {
                    if !claim_transfers.is_empty() {
                        return false;
                    }
                }
                AbstractOperation::Crash {
                    frontier_lower_bound,
                    ..
                } => {
                    if !frontier_lower_bound.is_empty() {
                        return false;
                    }
                }
                AbstractOperation::Jump {
                    cleanup_actions, ..
                }
                | AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if cleanup_has_invoke_owned(cleanup_actions) {
                        return false;
                    }
                }
                AbstractOperation::ReturnStructural {
                    returned_claims,
                    cleanup_actions,
                    ..
                } => {
                    if !returned_claims.is_empty() || cleanup_has_invoke_owned(cleanup_actions) {
                        return false;
                    }
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if cleanup_has_invoke_owned(&when_true.cleanup_actions)
                        || cleanup_has_invoke_owned(&when_false.cleanup_actions)
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    if cases
                        .iter()
                        .any(|case| cleanup_has_invoke_owned(&case.cleanup_actions))
                    {
                        return false;
                    }
                }
                AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedFloatTernary { .. } => {}
                AbstractOperation::StructuralLeafCopy {
                    package_storage_type: Some(_),
                    ..
                } => return false,
                AbstractOperation::StructuralLeafCopy {
                    package_storage_type: None,
                    ..
                }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. } => {}
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn find_next_inline_site(
    caller: &AbstractFunction,
    read_slots: &[Option<AbstractFunction>],
    caller_idx: usize,
    machine_index: &DenseIdMap<MachineId, usize>,
    is_cyclic: &[bool],
    call_site_counts: &[usize],
    callee_facts: &[CalleeInlineFacts],
    excluded_machines: &DenseIdMap<MachineId, ()>,
    lowering_facts: &AdmittedLoweringFacts,
    structural_types: &[StructuralTypeDeclaration],
    mode: InlineMode,
    caller_ops: usize,
    caller_local_bytes: u64,
    start_block: usize,
    start_op: usize,
    caller_roots: &mut Option<DenseIdMap<PlaceId, StructuralWindowRoot>>,
) -> Option<(usize, usize, usize)> {
    for (block_idx, block) in caller.blocks.iter().enumerate().skip(start_block) {
        let first_op = if block_idx == start_block {
            start_op
        } else {
            0
        };
        for (op_idx, operation) in block.operations.iter().enumerate().skip(first_op) {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only Call and StructuralCall operations are inlining candidates"
            )]
            let (callee_machine, scalar_args, structural_args, call_result_multiplicity) =
                match operation {
                    AbstractOperation::Call {
                        suspension_crossing: None,
                        callee,
                        arguments,
                        ..
                    } => (*callee, arguments.as_slice(), &[][..], None),
                    AbstractOperation::CallStructural {
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(callee),
                        opening: None,
                        arguments,
                        structural_arguments,
                        claim_transfers,
                        result,
                        ..
                    } if claim_transfers.is_empty() => {
                        let res_mult = match result {
                            AbstractStructuralCallResult::Structural { result, .. } => {
                                Some(result.multiplicity)
                            }
                            AbstractStructuralCallResult::Unit
                            | AbstractStructuralCallResult::Scalar(_) => None,
                        };
                        (
                            *callee,
                            arguments.as_slice(),
                            structural_arguments.as_slice(),
                            res_mult,
                        )
                    }
                    _ => continue,
                };
            let Some(&callee_idx) = machine_index.get(&callee_machine) else {
                continue;
            };
            if callee_idx == caller_idx || is_cyclic[callee_idx] {
                continue;
            }
            let Some(callee) = read_slots[callee_idx].as_ref() else {
                continue;
            };
            let mut facts = callee_facts[callee_idx];
            if scalar_args.len() != callee.parameters.len()
                || structural_args.len() != callee.structural_parameters.len()
            {
                continue;
            }
            if !facts.within_budget(
                callee,
                call_site_counts[callee_idx],
                mode,
                caller_ops,
                caller_local_bytes,
            ) {
                continue;
            }
            if !facts.is_sound(callee, lowering_facts, excluded_machines) {
                continue;
            }
            let roots = caller_roots.get_or_insert_with(|| collect_caller_window_roots(caller));
            if !call_site_arguments_compatible(
                callee,
                structural_args,
                call_result_multiplicity,
                roots,
                structural_types,
            ) {
                continue;
            }
            return Some((block_idx, op_idx, callee_idx));
        }
    }
    None
}

fn find_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    if let Some(index) = (id.get() as usize).checked_sub(1)
        && let Some(decl) = structural_types.get(index)
        && decl.id == id
    {
        return Some(decl);
    }
    structural_types.iter().find(|decl| decl.id == id)
}

fn try_convert_path_to_canonical(
    structural_types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    let mut result = Vec::with_capacity(path.len());
    let mut current_type = root_type;
    for segment in path {
        match segment {
            StructuralPathSegment::Field(identity) => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                    return None;
                };
                let field = fields.iter().find(|field| field.identity == *identity)?;
                result.push(CanonicalStructuralPathSegment::Field(field.id));
                match &field.field_type {
                    StructuralFieldType::Structural(next_type) => current_type = *next_type,
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => {}
                }
            }
            StructuralPathSegment::FixedIndex(index) => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::FixedArray { element, .. } = &decl.shape else {
                    return None;
                };
                result.push(CanonicalStructuralPathSegment::FixedIndex(*index));
                current_type = *element;
            }
            StructuralPathSegment::Case(case_id) => {
                result.push(CanonicalStructuralPathSegment::Case(*case_id));
            }
            StructuralPathSegment::Referent => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::Reference { referent, .. } = &decl.shape else {
                    return None;
                };
                result.push(CanonicalStructuralPathSegment::Referent);
                current_type = *referent;
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::RepresentationView { .. } => return None,
        }
    }
    Some(result)
}

fn root_multiplicity(root: &StructuralWindowRoot) -> terminal_psi::StructuralMultiplicity {
    match root {
        StructuralWindowRoot::Parameter(param) => param.multiplicity,
        StructuralWindowRoot::OwnedResult { result, .. } => result.multiplicity,
        StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => parameter.multiplicity,
    }
}

fn root_access(
    root: &StructuralWindowRoot,
    structural_types: &[StructuralTypeDeclaration],
) -> Option<StructuralAccess> {
    match root {
        StructuralWindowRoot::Parameter(param) => Some(param.access),
        StructuralWindowRoot::OwnedResult { result, .. } => {
            terminal_semantics::descriptor_results::descriptor_value_access(
                structural_types.iter(),
                result.structural_type,
                result.multiplicity,
            )
        }
        StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => Some(parameter.access),
    }
}

fn arg_path_crosses_canonical_view(
    structural_types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    (0..path.len()).any(|position| {
        terminal_semantics::runtime_structural_path_tip(
            structural_types.iter(),
            root_type,
            &path[..position],
        )
        .is_some_and(|decl| decl.shape.is_canonical_view_descriptor())
    })
}

fn callee_place_multiplicity(
    callee: &AbstractFunction,
    place: PlaceId,
) -> Option<terminal_psi::StructuralMultiplicity> {
    if let Some(param) = callee
        .structural_parameters
        .iter()
        .find(|param| param.place == place)
    {
        return Some(param.multiplicity);
    }
    for block in &callee.blocks {
        if let Some(param) = block
            .structural_parameters
            .iter()
            .find(|param| param.place == place)
        {
            return Some(param.multiplicity);
        }
        for op in &block.operations {
            if let Some((_, res)) = operation_structural_result(op)
                && res.place == place
            {
                return Some(res.multiplicity);
            }
        }
    }
    None
}

fn call_site_arguments_compatible(
    callee: &AbstractFunction,
    structural_args: &[StructuralArgument],
    call_result_multiplicity: Option<terminal_psi::StructuralMultiplicity>,
    caller_roots: &DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let mut param_arg_by_place: DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    > = DenseIdMap::new();
    for (param, arg) in callee.structural_parameters.iter().zip(structural_args) {
        if let Some(param_decl) = find_structural_type(structural_types, param.structural_type)
            && param_decl.shape.is_view_descriptor()
        {
            // View-descriptor parameters may cross a call boundary with a
            // different descriptor `StructuralTypeId` or occurrence access
            // (see `structural_actual_matches`). Allow substitution whenever
            // the caller argument preserves descriptor geometry without
            // widening access (exact access match or `MutableBorrow` -> `SharedBorrow`).
            let descriptor_has_access = matches!(
                param_decl.shape,
                StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                } | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) }
                        | terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: Some(_),
                            ..
                        }
                )
            );
            let compatible_descriptor = arg.path.is_empty()
                && caller_roots.get(&arg.place).is_some_and(|root| {
                    if root.structural_type() == param.structural_type
                        && (descriptor_has_access
                            || root_access(root, structural_types) == Some(param.access))
                    {
                        return true;
                    }
                    let Some(root_decl) =
                        find_structural_type(structural_types, root.structural_type())
                    else {
                        return false;
                    };
                    if !terminal_semantics::descriptor_geometry_matches(
                        &root_decl.shape,
                        &param_decl.shape,
                    ) {
                        return false;
                    }
                    let root_eff = root_access(root, structural_types);
                    root_eff == Some(param.access)
                        || (root_eff == Some(StructuralAccess::MutableBorrow)
                            && param.access == StructuralAccess::SharedBorrow)
                });
            if !compatible_descriptor {
                return false;
            }
        }
        if param.access == StructuralAccess::Owned {
            let byte_size = callee
                .place_facts
                .binary_search_by_key(&param.place, |fact| fact.place)
                .ok()
                .map_or(0, |index| callee.place_facts[index].byte_size);
            if byte_size > 64 {
                return false;
            }
            if arg.path.is_empty()
                && !caller_roots
                    .get(&arg.place)
                    .is_some_and(|root| root_multiplicity(root) == param.multiplicity)
            {
                return false;
            }
        }
        param_arg_by_place.insert(param.place, (param, arg));
    }

    for block in &callee.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::StoreStructuralField { destination, .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => {
                    let place = destination.place();
                    if let Some((_, arg)) = param_arg_by_place.get(&place)
                        && !caller_roots.contains_key(&arg.place)
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralScalarFieldRead { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        let Some(root) = caller_roots.get(&arg.place) else {
                            return false;
                        };
                        if try_convert_path_to_canonical(
                            structural_types,
                            root.structural_type(),
                            &arg.path,
                        )
                        .is_none()
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::StructuralLeafCopy {
                    source,
                    path,
                    package_storage_type,
                    ..
                } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source) {
                        if !arg.path.is_empty() && package_storage_type.is_some() {
                            return false;
                        }
                        if !arg.path.is_empty() && matches!(path, StructuralCopyPath::Case(_)) {
                            let Some(root) = caller_roots.get(&arg.place) else {
                                return false;
                            };
                            if try_convert_path_to_canonical(
                                structural_types,
                                root.structural_type(),
                                &arg.path,
                            )
                            .is_none()
                            {
                                return false;
                            }
                        }
                    }
                }
                AbstractOperation::PrimitiveLocalStore { destination, .. }
                | AbstractOperation::EstablishElementView { destination, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(destination)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                } => {
                    if let Some((_, arg)) = param_arg_by_place.get(destination)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralByteSequenceFieldStore { source, .. }
                | AbstractOperation::StructuralByteViewFieldStore { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::PrefetchRead { source, .. },
                    ..
                } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ReturnStructural { source, .. } => {
                    if let Some((param, arg)) = param_arg_by_place.get(source)
                        && (!arg.path.is_empty()
                            || caller_roots
                                .get(&arg.place)
                                .is_none_or(|root| root.structural_type() != param.structural_type))
                    {
                        return false;
                    }
                    if let Some(expected_mult) = call_result_multiplicity
                        && callee_place_multiplicity(callee, *source) != Some(expected_mult)
                    {
                        return false;
                    }
                }
                AbstractOperation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    if !structural_bindings.iter().all(|binding| {
                        structural_binding_compatible(
                            binding,
                            &param_arg_by_place,
                            caller_roots,
                            structural_types,
                        )
                    }) || !cleanup_actions_compatible(cleanup_actions, &param_arg_by_place)
                    {
                        return false;
                    }
                }
                AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if !cleanup_actions_compatible(cleanup_actions, &param_arg_by_place) {
                        return false;
                    }
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if !when_true
                        .structural_bindings
                        .iter()
                        .chain(&when_false.structural_bindings)
                        .all(|binding| {
                            structural_binding_compatible(
                                binding,
                                &param_arg_by_place,
                                caller_roots,
                                structural_types,
                            )
                        })
                        || !cleanup_actions_compatible(
                            &when_true.cleanup_actions,
                            &param_arg_by_place,
                        )
                        || !cleanup_actions_compatible(
                            &when_false.cleanup_actions,
                            &param_arg_by_place,
                        )
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCase { source, cases, .. } => {
                    if let Some((param, arg)) = param_arg_by_place.get(source) {
                        let is_element_view =
                            find_structural_type(structural_types, param.structural_type)
                                .is_some_and(|decl| {
                                    matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                                });
                        if !arg.path.is_empty() || is_element_view {
                            return false;
                        }
                    }
                    if cases.iter().any(|case| {
                        !case.structural_bindings.iter().all(|binding| {
                            structural_binding_compatible(
                                binding,
                                &param_arg_by_place,
                                caller_roots,
                                structural_types,
                            )
                        }) || !cleanup_actions_compatible(
                            &case.cleanup_actions,
                            &param_arg_by_place,
                        )
                    }) {
                        return false;
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. } => {}
                AbstractOperation::PrimitiveScalarRead { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                        && (arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                            || caller_roots.get(&arg.place).is_none_or(|root| {
                                arg_path_crosses_canonical_view(
                                    structural_types,
                                    root.structural_type(),
                                    &arg.path,
                                )
                            }))
                    {
                        return false;
                    }
                }
                AbstractOperation::EstablishRecord { fields, .. }
                | AbstractOperation::EstablishCase { fields, .. } => {
                    for field in fields {
                        if let RecordFieldValue::Structural(src) = &field.value
                            && let Some((_, arg)) = param_arg_by_place.get(&src.place)
                            && arg.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for src in elements {
                        if let Some((_, arg)) = param_arg_by_place.get(&src.place)
                            && arg.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::DecomposeStructuralValue {
                    subject: source, ..
                }
                | AbstractOperation::TransformContent { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                        && arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCaseMembership { source, .. }
                | AbstractOperation::ReleaseReference { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::ExternalCompletion { .. } => {
                    if structural_args.iter().any(|arg| {
                        arg.path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    }) {
                        return false;
                    }
                }
                AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::Call { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
                AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                        && arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    for source in [left, right] {
                        if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                            && arg.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::PackedIntegerTernary { a, b, c, .. }
                | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
                    for source in [a, b, c] {
                        if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                            && arg.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

fn structural_binding_compatible(
    binding: &AbstractStructuralBinding,
    param_arg_by_place: &DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    >,
    caller_roots: &DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let Some((param, arg)) = param_arg_by_place.get(&binding.argument.place) else {
        return true;
    };
    if arg
        .path
        .iter()
        .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return false;
    }
    let Some(root) = caller_roots.get(&arg.place) else {
        return false;
    };
    if arg.path.is_empty() && root.structural_type() != param.structural_type {
        return false;
    }
    if matches!(
        binding.argument.access,
        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
    ) {
        match root {
            StructuralWindowRoot::OwnedResult { result, .. } => {
                if !matches!(
                    result.multiplicity,
                    terminal_psi::StructuralMultiplicity::Affine
                        | terminal_psi::StructuralMultiplicity::Unrestricted
                ) {
                    return false;
                }
                let Some(decl) = find_structural_type(structural_types, result.structural_type)
                else {
                    return false;
                };
                if decl.shape.is_view_descriptor()
                    || matches!(
                        decl.shape,
                        StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::PrimitiveScalar(_)
                    )
                {
                    return false;
                }
            }
            StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => {
                if !matches!(
                    parameter.multiplicity,
                    terminal_psi::StructuralMultiplicity::Affine
                        | terminal_psi::StructuralMultiplicity::Unrestricted
                ) {
                    return false;
                }
            }
            StructuralWindowRoot::Parameter(caller_param) => {
                if caller_param.access == StructuralAccess::SharedBorrow {
                    return false;
                }
                if caller_param.access == StructuralAccess::Owned
                    && !matches!(
                        caller_param.multiplicity,
                        terminal_psi::StructuralMultiplicity::Affine
                            | terminal_psi::StructuralMultiplicity::Unrestricted
                    )
                {
                    return false;
                }
            }
        }
    }
    true
}

fn cleanup_actions_compatible(
    actions: &[TerminalAffineCleanupAction],
    param_arg_by_place: &DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    >,
) -> bool {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => {
                if let Some((_, arg)) = param_arg_by_place.get(place)
                    && !arg.path.is_empty()
                {
                    return false;
                }
            }
            TerminalAffineCleanupAction::DiscardResidual(_) => {}
            TerminalAffineCleanupAction::InvokeOwned(_) => return false,
        }
    }
    true
}

fn collect_caller_window_roots(
    caller: &AbstractFunction,
) -> DenseIdMap<PlaceId, StructuralWindowRoot> {
    let mut roots = DenseIdMap::new();
    for param in &caller.structural_parameters {
        roots.insert(param.place, StructuralWindowRoot::Parameter(param.clone()));
    }
    for block in &caller.blocks {
        for param in &block.structural_parameters {
            let root = if param.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: block.block,
                    parameter: param.clone(),
                }
            } else {
                StructuralWindowRoot::Parameter(param.clone())
            };
            roots.insert(param.place, root);
        }
        for operation in &block.operations {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
    }
    roots
}

fn operation_structural_result(
    operation: &AbstractOperation,
) -> Option<(OperationId, &StructuralOperationResult)> {
    match operation {
        AbstractOperation::EstablishRecord {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishCase {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishScalarArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishStructuralArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishZeroedStructural {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishStructuralLocal {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishPrimitiveLocal {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerUnary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerBinary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerTernary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatUnary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatBinary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatTernary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::StructuralLeafCopy {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MoveStructuralField {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MoveStructuralValue {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ByteSequenceSubslice {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishElementView {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ElementViewSubslice {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ElementViewFixedArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishByteSequenceConcatenation {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishAccessReference {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::BorrowAt {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::UpgradeMutability {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishReference {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::TransformContent {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::SplitActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MergeActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishNativeCodeLayout {
            psi_operation,
            result,
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::CallStructural {
            psi_operation,
            result: AbstractStructuralCallResult::Structural { result, .. },
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::BoundaryCall {
            psi_operation,
            result: AbstractBoundaryResult::Structural(result),
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::AtomicEvent {
            psi_operation,
            event: AbstractAtomicEvent::CompareExchangeOnce { outcome, .. },
            ..
        } => Some((*psi_operation, outcome)),
        AbstractOperation::CallStructural {
            result: AbstractStructuralCallResult::Unit | AbstractStructuralCallResult::Scalar(_),
            ..
        }
        | AbstractOperation::BoundaryCall {
            result: AbstractBoundaryResult::Unit | AbstractBoundaryResult::Scalar(_),
            ..
        }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::Call { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}

struct IdAllocator {
    next_block: u64,
    next_value: u64,
    next_place: u64,
    next_op: u64,
    next_edge: u64,
    next_obligation: u64,
}

impl IdAllocator {
    fn from_function(function: &AbstractFunction) -> Self {
        let mut max_block = function.entry.get();
        let mut max_value = 0u64;
        let mut max_place = 0u64;
        let mut max_op = 0u64;
        let mut max_edge = 0u64;

        for p in &function.parameters {
            max_value = max_value.max(p.value.get());
        }
        for p in &function.structural_parameters {
            max_place = max_place.max(p.place.get());
        }
        match &function.result {
            AbstractFunctionResult::Unit => {}
            AbstractFunctionResult::Scalar(res) => max_value = max_value.max(res.value.get()),
            AbstractFunctionResult::Structural(res) => max_place = max_place.max(res.place.get()),
        }
        for block in &function.blocks {
            max_block = max_block.max(block.block.get());
            for p in &block.parameters {
                max_value = max_value.max(p.value.get());
            }
            for p in &block.structural_parameters {
                max_place = max_place.max(p.place.get());
            }
            for op in &block.operations {
                scan_op_max_ids(
                    op,
                    &mut max_value,
                    &mut max_place,
                    &mut max_op,
                    &mut max_edge,
                );
            }
        }
        let max_obligation = function
            .inlined_origins
            .obligations
            .iter()
            .map(|row| row.obligation.get())
            .max()
            .unwrap_or(0)
            .max(1_000_000_000);
        Self {
            next_block: max_block.saturating_add(1),
            next_value: max_value.saturating_add(1),
            next_place: max_place.saturating_add(1),
            next_op: max_op.saturating_add(1),
            next_edge: max_edge.saturating_add(1),
            next_obligation: max_obligation.saturating_add(1),
        }
    }

    fn alloc_block(&mut self) -> BlockId {
        let id = BlockId::new(self.next_block).expect("block id overflow");
        self.next_block += 1;
        id
    }

    fn alloc_value(&mut self) -> ValueId {
        let id = ValueId::new(self.next_value).expect("value id overflow");
        self.next_value += 1;
        id
    }

    fn alloc_place(&mut self) -> PlaceId {
        let id = PlaceId::new(self.next_place).expect("place id overflow");
        self.next_place += 1;
        id
    }

    fn alloc_op(&mut self) -> OperationId {
        let id = OperationId::new(self.next_op).expect("operation id overflow");
        self.next_op += 1;
        id
    }

    fn alloc_edge(&mut self) -> EdgeId {
        let id = EdgeId::new(self.next_edge).expect("edge id overflow");
        self.next_edge += 1;
        id
    }
}

fn scan_op_max_ids(
    op: &AbstractOperation,
    max_value: &mut u64,
    max_place: &mut u64,
    max_op: &mut u64,
    max_edge: &mut u64,
) {
    if let Some(op_id) = op.psi_operation() {
        *max_op = (*max_op).max(op_id.get());
    }
    if let Some((_, res)) = operation_structural_result(op) {
        *max_place = (*max_place).max(res.place.get());
    }
    if let Some((val, _)) = optimization_unit::operation_definition(op) {
        *max_value = (*max_value).max(val.get());
    }
    match op {
        AbstractOperation::EstablishByteSequenceLiteral { place, .. }
        | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
            *max_place = (*max_place).max(place.id.get());
        }
        AbstractOperation::ReturnStructural {
            psi_edge,
            trivial_affine_locals,
            ..
        } => {
            *max_edge = (*max_edge).max(psi_edge.get());
            for (local_op, place, _) in trivial_affine_locals {
                *max_op = (*max_op).max(local_op.get());
                *max_place = (*max_place).max(place.id.get());
            }
        }
        AbstractOperation::Jump { psi_edge, .. }
        | AbstractOperation::Return { psi_edge, .. }
        | AbstractOperation::ReturnUnit { psi_edge, .. }
        | AbstractOperation::EliminateEmpty { psi_edge, .. }
        | AbstractOperation::InvokeNoNormal { psi_edge, .. }
        | AbstractOperation::ExternalCompletion { psi_edge, .. }
        | AbstractOperation::Crash { psi_edge, .. }
        | AbstractOperation::PrivilegeExit { psi_edge, .. } => {
            *max_edge = (*max_edge).max(psi_edge.get());
        }
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            *max_edge = (*max_edge).max(when_true.psi_edge.get());
            *max_edge = (*max_edge).max(when_false.psi_edge.get());
        }
        AbstractOperation::StructuralCase { cases, .. } => {
            for case in cases {
                *max_edge = (*max_edge).max(case.psi_edge.get());
            }
        }
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::CallStructural { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::Call { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. } => {}
    }
}

#[derive(Clone)]
enum PlaceSubst {
    CallerArg {
        arg: StructuralArgument,
        root: Option<StructuralWindowRoot>,
    },
    Fresh(PlaceId),
}

struct Remapper<'a> {
    structural_types: &'a [StructuralTypeDeclaration],
    value_map: DenseIdMap<ValueId, ValueId>,
    place_map: DenseIdMap<PlaceId, PlaceSubst>,
    op_map: DenseIdMap<OperationId, OperationId>,
    edge_map: DenseIdMap<EdgeId, EdgeId>,
    block_map: DenseIdMap<BlockId, BlockId>,
    new_window_roots: DenseIdMap<PlaceId, StructuralWindowRoot>,
    caller_obligation_origins: Vec<(ObligationId, (MachineId, OperationId, ObligationId))>,
    current_op: Cell<Option<OperationId>>,
    next_obligation: Cell<u64>,
    emitted_obligation_origins: RefCell<Vec<InlinedObligationOrigin>>,
}

impl<'a> Remapper<'a> {
    fn map_value(&self, v: ValueId) -> ValueId {
        self.value_map.get(&v).copied().unwrap_or(v)
    }

    fn map_result(&self, r: AbstractResult) -> AbstractResult {
        AbstractResult {
            value: self.map_value(r.value),
            scalar_type: r.scalar_type,
        }
    }

    fn map_op(&self, op: OperationId) -> OperationId {
        self.op_map.get(&op).copied().unwrap_or(op)
    }

    fn map_edge(&self, edge: EdgeId) -> EdgeId {
        self.edge_map.get(&edge).copied().unwrap_or(edge)
    }

    fn map_block(&self, block: BlockId) -> BlockId {
        self.block_map.get(&block).copied().unwrap_or(block)
    }

    fn map_fresh_place(&self, p: PlaceId) -> PlaceId {
        match self.place_map.get(&p) {
            Some(PlaceSubst::Fresh(fresh)) => *fresh,
            Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
            None => p,
        }
    }

    fn map_op_result(&self, res: &StructuralOperationResult) -> StructuralOperationResult {
        let mut out = res.clone();
        out.place = self.map_fresh_place(res.place);
        out
    }

    fn map_path_segments(&self, segments: &[StructuralPathSegment]) -> Vec<StructuralPathSegment> {
        segments
            .iter()
            .map(|seg| match seg {
                StructuralPathSegment::RuntimeIndex { index, obligation } => {
                    StructuralPathSegment::RuntimeIndex {
                        index: self.map_value(*index),
                        obligation: *obligation,
                    }
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::Case(_)
                | StructuralPathSegment::Field(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. }
                | StructuralPathSegment::Referent => seg.clone(),
            })
            .collect()
    }

    fn push_caller_arg_path(
        &self,
        out: &mut Vec<StructuralPathSegment>,
        caller_path: &[StructuralPathSegment],
    ) {
        if self.caller_obligation_origins.is_empty() {
            out.extend_from_slice(caller_path);
            return;
        }
        for seg in caller_path {
            if let StructuralPathSegment::RuntimeIndex { index, obligation } = seg {
                let current_op = self
                    .current_op
                    .get()
                    .expect("splicing RuntimeIndex into operation with psi_operation");
                let &(_, (origin_machine, origin_operation, origin_obligation)) = self
                    .caller_obligation_origins
                    .iter()
                    .find(|(obl, _)| obl == obligation)
                    .expect("pre-resolved caller RuntimeIndex obligation origin");
                let raw = self.next_obligation.get();
                self.next_obligation.set(raw + 1);
                let fresh_obligation = ObligationId::new(raw).expect("obligation id overflow");
                self.emitted_obligation_origins
                    .borrow_mut()
                    .push(InlinedObligationOrigin {
                        operation: current_op,
                        obligation: fresh_obligation,
                        origin_machine,
                        origin_operation,
                        origin_obligation,
                    });
                out.push(StructuralPathSegment::RuntimeIndex {
                    index: *index,
                    obligation: fresh_obligation,
                });
            } else {
                out.push(seg.clone());
            }
        }
    }

    fn map_structural_arg(&self, formal: &StructuralArgument) -> StructuralArgument {
        let mapped_tail = self.map_path_segments(&formal.path);
        match self.place_map.get(&formal.place) {
            Some(PlaceSubst::CallerArg { arg, .. }) => {
                let mut path = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut path, &arg.path);
                path.extend(mapped_tail);
                StructuralArgument {
                    place: arg.place,
                    path,
                    access: formal.access,
                }
            }
            Some(PlaceSubst::Fresh(fresh)) => StructuralArgument {
                place: *fresh,
                path: mapped_tail,
                access: formal.access,
            },
            None => StructuralArgument {
                place: formal.place,
                path: mapped_tail,
                access: formal.access,
            },
        }
    }

    fn map_place_and_path(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> (PlaceId, Vec<StructuralPathSegment>) {
        let mapped_tail = self.map_path_segments(path);
        match self.place_map.get(&place) {
            Some(PlaceSubst::CallerArg { arg, .. }) => {
                let mut out = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut out, &arg.path);
                out.extend(mapped_tail);
                (arg.place, out)
            }
            Some(PlaceSubst::Fresh(fresh)) => (*fresh, mapped_tail),
            None => (place, mapped_tail),
        }
    }

    fn map_place_and_canonical_path(
        &self,
        place: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> (PlaceId, Vec<CanonicalStructuralPathSegment>) {
        match self.place_map.get(&place) {
            Some(PlaceSubst::CallerArg { arg, root }) => {
                if arg.path.is_empty() {
                    return (arg.place, path.to_vec());
                }
                let root_type = root
                    .as_ref()
                    .expect("checked root for canonical arg path")
                    .structural_type();
                let mut prefix =
                    try_convert_path_to_canonical(self.structural_types, root_type, &arg.path)
                        .expect("prechecked canonical path conversion");
                prefix.extend_from_slice(path);
                (arg.place, prefix)
            }
            Some(PlaceSubst::Fresh(fresh)) => (*fresh, path.to_vec()),
            None => (place, path.to_vec()),
        }
    }

    fn map_window_root_and_path(
        &self,
        dest: &StructuralWindowRoot,
        path: &[StructuralPathSegment],
    ) -> (StructuralWindowRoot, Vec<StructuralPathSegment>) {
        let mapped_tail = self.map_path_segments(path);
        let orig_place = dest.place();
        match self.place_map.get(&orig_place) {
            Some(PlaceSubst::CallerArg { arg, root }) => {
                let caller_root = root
                    .as_ref()
                    .expect("prechecked caller StructuralWindowRoot")
                    .clone();
                let mut out = Vec::with_capacity(arg.path.len() + mapped_tail.len());
                self.push_caller_arg_path(&mut out, &arg.path);
                out.extend(mapped_tail);
                (caller_root, out)
            }
            Some(PlaceSubst::Fresh(fresh)) => {
                if let Some(remapped_root) = self.new_window_roots.get(fresh) {
                    return (remapped_root.clone(), mapped_tail);
                }
                let remapped_root = match dest {
                    StructuralWindowRoot::Parameter(param) => {
                        let mut p = param.clone();
                        p.place = *fresh;
                        StructuralWindowRoot::Parameter(p)
                    }
                    StructuralWindowRoot::OwnedResult { producer, result } => {
                        let mut r = result.clone();
                        r.place = *fresh;
                        StructuralWindowRoot::OwnedResult {
                            producer: self.map_op(*producer),
                            result: r,
                        }
                    }
                    StructuralWindowRoot::OwnedBlockParameter { block, parameter } => {
                        let mut p = parameter.clone();
                        p.place = *fresh;
                        StructuralWindowRoot::OwnedBlockParameter {
                            block: self.map_block(*block),
                            parameter: p,
                        }
                    }
                };
                (remapped_root, mapped_tail)
            }
            None => (dest.clone(), mapped_tail),
        }
    }

    fn map_byte_seq_operand(&self, operand: &ByteSequenceOperand) -> ByteSequenceOperand {
        match operand {
            ByteSequenceOperand::Whole { source, length } => ByteSequenceOperand::Whole {
                source: self.map_structural_arg(source),
                length: self.map_value(*length),
            },
            ByteSequenceOperand::Field {
                source,
                field,
                length,
            } => ByteSequenceOperand::Field {
                source: self.map_structural_arg(source),
                field: *field,
                length: self.map_value(*length),
            },
        }
    }

    fn map_record_fields(&self, fields: &[RecordFieldInitializer]) -> Vec<RecordFieldInitializer> {
        fields
            .iter()
            .map(|init| RecordFieldInitializer {
                field: init.field,
                value: match &init.value {
                    RecordFieldValue::Uninitialized => RecordFieldValue::Uninitialized,
                    RecordFieldValue::PendingScalar { value } => RecordFieldValue::PendingScalar {
                        value: self.map_value(*value),
                    },
                    RecordFieldValue::Scalar {
                        value,
                        range_obligation,
                    } => RecordFieldValue::Scalar {
                        value: self.map_value(*value),
                        range_obligation: *range_obligation,
                    },
                    RecordFieldValue::Structural(arg) => {
                        RecordFieldValue::Structural(self.map_structural_arg(arg))
                    }
                },
            })
            .collect()
    }

    fn map_cleanup_actions(
        &self,
        actions: &[TerminalAffineCleanupAction],
    ) -> Vec<TerminalAffineCleanupAction> {
        actions
            .iter()
            .map(|action| match action {
                TerminalAffineCleanupAction::DiscardRoot(place) => {
                    TerminalAffineCleanupAction::DiscardRoot(self.map_fresh_place(*place))
                }
                TerminalAffineCleanupAction::RetireHome(place) => {
                    TerminalAffineCleanupAction::RetireHome(self.map_fresh_place(*place))
                }
                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    let (place, path) = self.map_place_and_path(discard.place, &discard.path);
                    let mut out = discard.clone();
                    out.place = place;
                    out.path = path;
                    TerminalAffineCleanupAction::DiscardResidual(out)
                }
                TerminalAffineCleanupAction::InvokeOwned(_) => {
                    unreachable!("InvokeOwned callees are rejected before inlining")
                }
            })
            .collect()
    }

    fn map_bindings(&self, bindings: &[ValueBinding]) -> Vec<ValueBinding> {
        bindings
            .iter()
            .map(|b| ValueBinding {
                parameter: self.map_value(b.parameter),
                argument: self.map_value(b.argument),
                scalar_type: b.scalar_type,
            })
            .collect()
    }

    fn map_structural_bindings(
        &self,
        bindings: &[AbstractStructuralBinding],
    ) -> Vec<AbstractStructuralBinding> {
        bindings
            .iter()
            .map(|b| AbstractStructuralBinding {
                parameter: self.map_fresh_place(b.parameter),
                argument: self.map_structural_arg(&b.argument),
            })
            .collect()
    }

    fn map_successor(&self, succ: &AbstractSuccessor) -> AbstractSuccessor {
        AbstractSuccessor {
            psi_edge: self.map_edge(succ.psi_edge),
            target: self.map_block(succ.target),
            bindings: self.map_bindings(&succ.bindings),
            structural_bindings: self.map_structural_bindings(&succ.structural_bindings),
            cleanup_actions: self.map_cleanup_actions(&succ.cleanup_actions),
        }
    }

    fn map_atomic_edge(&self, edge: &AtomicResidencyEdge) -> AtomicResidencyEdge {
        match edge {
            AtomicResidencyEdge::InitialResidency => AtomicResidencyEdge::InitialResidency,
            AtomicResidencyEdge::Write { operation } => AtomicResidencyEdge::Write {
                operation: self.map_op(*operation),
            },
            AtomicResidencyEdge::AfterEffect { operation } => AtomicResidencyEdge::AfterEffect {
                operation: self.map_op(*operation),
            },
            AtomicResidencyEdge::PathAlternatives { sources } => {
                AtomicResidencyEdge::PathAlternatives {
                    sources: sources
                        .iter()
                        .map(|src| match src {
                            AtomicResidencySource::Initial => AtomicResidencySource::Initial,
                            AtomicResidencySource::Write { operation } => {
                                AtomicResidencySource::Write {
                                    operation: self.map_op(*operation),
                                }
                            }
                            AtomicResidencySource::AfterEffect { operation } => {
                                AtomicResidencySource::AfterEffect {
                                    operation: self.map_op(*operation),
                                }
                            }
                        })
                        .collect(),
                }
            }
        }
    }

    fn map_operation(&self, op: &AbstractOperation) -> AbstractOperation {
        self.current_op
            .set(op.psi_operation().map(|id| self.map_op(id)));
        match op {
            AbstractOperation::MachineAddress {
                psi_operation,
                result,
                machine,
            } => AbstractOperation::MachineAddress {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                machine: *machine,
            },
            AbstractOperation::ObserveStorageLocation {
                query,
                psi_operation,
                result,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::ObserveStorageLocation {
                    query: *query,
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                }
            }
            AbstractOperation::EstablishScalarArray {
                psi_operation,
                result,
                elements,
            } => AbstractOperation::EstablishScalarArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                elements: elements.iter().map(|v| self.map_value(*v)).collect(),
            },
            AbstractOperation::EstablishStructuralArray {
                psi_operation,
                result,
                elements,
            } => AbstractOperation::EstablishStructuralArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                elements: elements
                    .iter()
                    .map(|a| self.map_structural_arg(a))
                    .collect(),
            },
            AbstractOperation::EstablishPrimitiveLocal {
                psi_operation,
                result,
                value,
                range_obligation,
            } => AbstractOperation::EstablishPrimitiveLocal {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                value: self.map_result(*value),
                range_obligation: *range_obligation,
            },
            AbstractOperation::PrimitiveLocalStore {
                psi_operation,
                destination,
                value,
            } => AbstractOperation::PrimitiveLocalStore {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_fresh_place(*destination),
                value: self.map_result(*value),
            },
            AbstractOperation::PrimitiveScalarRead {
                storage_scalar,
                psi_operation,
                result,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::PrimitiveScalarRead {
                    storage_scalar: *storage_scalar,
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                }
            }
            AbstractOperation::StructuralCaseMembership {
                psi_operation,
                result,
                source,
                path,
                case,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralCaseMembership {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    case: *case,
                }
            }
            AbstractOperation::ByteSequenceSubslice {
                psi_operation,
                result,
                source,
                start,
                end,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceSubslice {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                start: self.map_value(*start),
                end: self.map_value(*end),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ByteSequenceRead {
                psi_operation,
                result,
                source,
                index,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceRead {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
                index: self.map_value(*index),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ByteSequencePredicate {
                psi_operation,
                result,
                operand,
                predicate,
            } => AbstractOperation::ByteSequencePredicate {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                operand: self.map_byte_seq_operand(operand),
                predicate: *predicate,
            },
            AbstractOperation::ByteSequenceEqual {
                psi_operation,
                result,
                left,
                right,
            } => AbstractOperation::ByteSequenceEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                left: self.map_byte_seq_operand(left),
                right: self.map_byte_seq_operand(right),
            },
            AbstractOperation::ByteSequenceWrite {
                psi_operation,
                destination,
                index,
                value,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceWrite {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_structural_arg(destination),
                index: self.map_value(*index),
                value: self.map_value(*value),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::StructuralByteSequenceFieldByteStore {
                psi_operation,
                destination,
                path,
                field,
                index,
                value,
                length,
                obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteSequenceFieldByteStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    index: self.map_value(*index),
                    value: self.map_value(*value),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::ByteSequenceStore {
                psi_operation,
                destination,
                source,
                length,
                obligation,
            } => AbstractOperation::ByteSequenceStore {
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_fresh_place(*destination),
                source: self.map_fresh_place(*source),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::StructuralByteSequenceFieldStore {
                psi_operation,
                destination,
                path,
                field,
                source,
                length,
                obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteSequenceFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    source: self.map_fresh_place(*source),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::StructuralByteViewFieldStore {
                psi_operation,
                destination,
                path,
                field,
                source,
                predicate_obligation,
            } => {
                let (destination, path) = self.map_place_and_path(*destination, path);
                AbstractOperation::StructuralByteViewFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    source: self.map_fresh_place(*source),
                    predicate_obligation: *predicate_obligation,
                }
            }
            AbstractOperation::StructuralByteSequenceFieldRead {
                psi_operation,
                result,
                source,
                path,
                field,
                index,
                length,
                obligation,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralByteSequenceFieldRead {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                    index: self.map_value(*index),
                    length: self.map_value(*length),
                    obligation: *obligation,
                }
            }
            AbstractOperation::StructuralByteSequenceFieldLength {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralByteSequenceFieldLength {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::ByteSequenceLength {
                psi_operation,
                result,
                source,
            } => AbstractOperation::ByteSequenceLength {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::EstablishElementView {
                psi_operation,
                result,
                destination,
                source,
                element,
                region,
            } => AbstractOperation::EstablishElementView {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                destination: self.map_fresh_place(*destination),
                source: self.map_structural_arg(source),
                element: *element,
                region: match region {
                    ElementViewRegion::WholeCollection => ElementViewRegion::WholeCollection,
                    ElementViewRegion::WholeRepresentation {
                        source_length,
                        obligation,
                    } => ElementViewRegion::WholeRepresentation {
                        source_length: self.map_value(*source_length),
                        obligation: *obligation,
                    },
                    ElementViewRegion::RepresentationBytes {
                        start,
                        end,
                        obligation,
                    } => ElementViewRegion::RepresentationBytes {
                        start: self.map_value(*start),
                        end: self.map_value(*end),
                        obligation: *obligation,
                    },
                },
            },
            AbstractOperation::ElementViewLength {
                psi_operation,
                result,
                source,
            } => AbstractOperation::ElementViewLength {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::ElementViewRead {
                psi_operation,
                result,
                source,
                index,
                length,
                obligation,
                path,
            } => AbstractOperation::ElementViewRead {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                source: self.map_structural_arg(source),
                index: self.map_value(*index),
                length: self.map_value(*length),
                obligation: *obligation,
                path: self.map_path_segments(path),
            },
            AbstractOperation::ElementViewWrite {
                path,
                psi_operation,
                destination,
                index,
                value,
                length,
                obligation,
            } => AbstractOperation::ElementViewWrite {
                path: self.map_path_segments(path),
                psi_operation: self.map_op(*psi_operation),
                destination: self.map_structural_arg(destination),
                index: self.map_value(*index),
                value: self.map_value(*value),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ElementViewSubslice {
                psi_operation,
                result,
                source,
                start,
                end,
                length,
                obligation,
            } => AbstractOperation::ElementViewSubslice {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                start: self.map_value(*start),
                end: self.map_value(*end),
                length: self.map_value(*length),
                obligation: *obligation,
            },
            AbstractOperation::ElementViewFixedArray {
                psi_operation,
                result,
                source,
                length,
                extent,
                obligation,
            } => AbstractOperation::ElementViewFixedArray {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                length: self.map_value(*length),
                extent: *extent,
                obligation: *obligation,
            },
            AbstractOperation::WriteOnlyPrimitiveStore {
                psi_operation,
                destination,
                path,
                value,
                range_obligation,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::WriteOnlyPrimitiveStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    value: self.map_result(*value),
                    range_obligation: *range_obligation,
                }
            }
            AbstractOperation::StructuralScalarFieldStore {
                psi_operation,
                destination,
                path,
                field,
                opened_callable,
                value,
                range_obligation,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::StructuralScalarFieldStore {
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    opened_callable: *opened_callable,
                    value: self.map_result(*value),
                    range_obligation: *range_obligation,
                }
            }
            AbstractOperation::MoveStructuralField {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_window_root_and_path(source, path);
                AbstractOperation::MoveStructuralField {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_op_result(result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::MoveStructuralValue {
                psi_operation,
                result,
                source,
                package_storage_type,
            } => AbstractOperation::MoveStructuralValue {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                package_storage_type: *package_storage_type,
            },
            AbstractOperation::DecomposeStructuralValue {
                psi_operation,
                subject,
            } => AbstractOperation::DecomposeStructuralValue {
                psi_operation: self.map_op(*psi_operation),
                subject: self.map_structural_arg(subject),
            },
            AbstractOperation::TransformContent {
                psi_operation,
                result,
                source,
                parents,
                derivations,
            } => AbstractOperation::TransformContent {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                parents: parents.iter().map(|a| self.map_structural_arg(a)).collect(),
                derivations: derivations.clone(),
            },
            AbstractOperation::PackedIntegerUnary {
                psi_operation,
                result,
                operation,
                source,
            } => AbstractOperation::PackedIntegerUnary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                source: self.map_structural_arg(source),
            },
            AbstractOperation::PackedIntegerBinary {
                psi_operation,
                result,
                operation,
                left,
                right,
            } => AbstractOperation::PackedIntegerBinary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                left: self.map_structural_arg(left),
                right: self.map_structural_arg(right),
            },
            AbstractOperation::PackedFloatUnary {
                psi_operation,
                result,
                operation,
                source,
            } => AbstractOperation::PackedFloatUnary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                source: self.map_structural_arg(source),
            },
            AbstractOperation::PackedFloatBinary {
                psi_operation,
                result,
                operation,
                left,
                right,
            } => AbstractOperation::PackedFloatBinary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                left: self.map_structural_arg(left),
                right: self.map_structural_arg(right),
            },
            AbstractOperation::PackedIntegerTernary {
                psi_operation,
                result,
                operation,
                a,
                b,
                c,
            } => AbstractOperation::PackedIntegerTernary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                a: self.map_structural_arg(a),
                b: self.map_structural_arg(b),
                c: self.map_structural_arg(c),
            },
            AbstractOperation::PackedFloatTernary {
                psi_operation,
                result,
                operation,
                a,
                b,
                c,
            } => AbstractOperation::PackedFloatTernary {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                operation: *operation,
                a: self.map_structural_arg(a),
                b: self.map_structural_arg(b),
                c: self.map_structural_arg(c),
            },
            AbstractOperation::StructuralLeafCopy {
                psi_operation,
                result,
                source,
                path,
                package_storage_type,
            } => {
                let (source, path) = match path {
                    StructuralCopyPath::Ordinary(segs) => {
                        let (s, p) = self.map_place_and_path(*source, segs);
                        (s, StructuralCopyPath::Ordinary(p))
                    }
                    StructuralCopyPath::Case(segs) => {
                        let (s, p) = self.map_place_and_canonical_path(*source, segs);
                        (s, StructuralCopyPath::Case(p))
                    }
                };
                AbstractOperation::StructuralLeafCopy {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_op_result(result),
                    source,
                    path,
                    package_storage_type: *package_storage_type,
                }
            }
            AbstractOperation::StoreStructuralField {
                streaming,
                disposition,
                psi_operation,
                destination,
                path,
                field,
                value,
                opened_value_type,
            } => {
                let (destination, path) = self.map_window_root_and_path(destination, path);
                AbstractOperation::StoreStructuralField {
                    streaming: *streaming,
                    disposition: *disposition,
                    psi_operation: self.map_op(*psi_operation),
                    destination,
                    path,
                    field: *field,
                    value: self.map_structural_arg(value),
                    opened_value_type: *opened_value_type,
                }
            }
            AbstractOperation::AtomicEvent {
                psi_operation,
                event,
                resident_obligation,
                reads_from,
                modification_after,
            } => {
                let map_loc = |loc: &abstract_operations::atomic::AbstractAtomicLocation| {
                    let (root, path) = self.map_place_and_path(loc.root, &loc.path);
                    abstract_operations::atomic::AbstractAtomicLocation { root, path }
                };
                let mapped_event = match event {
                    AbstractAtomicEvent::Load {
                        location,
                        ordering,
                        result,
                    } => AbstractAtomicEvent::Load {
                        location: map_loc(location),
                        ordering: *ordering,
                        result: self.map_result(*result),
                    },
                    AbstractAtomicEvent::Store {
                        location,
                        ordering,
                        value,
                    } => AbstractAtomicEvent::Store {
                        location: map_loc(location),
                        ordering: *ordering,
                        value: self.map_value(*value),
                    },
                    AbstractAtomicEvent::ReadModifyWrite {
                        location,
                        operation,
                        ordering,
                        operand,
                        prior,
                    } => AbstractAtomicEvent::ReadModifyWrite {
                        location: map_loc(location),
                        operation: *operation,
                        ordering: *ordering,
                        operand: self.map_value(*operand),
                        prior: self.map_result(*prior),
                    },
                    AbstractAtomicEvent::Swap {
                        location,
                        ordering,
                        value,
                        prior,
                    } => AbstractAtomicEvent::Swap {
                        location: map_loc(location),
                        ordering: *ordering,
                        value: self.map_value(*value),
                        prior: self.map_result(*prior),
                    },
                    AbstractAtomicEvent::CompareExchange {
                        location,
                        success,
                        failure,
                        expected,
                        replacement,
                        observed,
                    } => AbstractAtomicEvent::CompareExchange {
                        location: map_loc(location),
                        success: *success,
                        failure: *failure,
                        expected: self.map_value(*expected),
                        replacement: self.map_value(*replacement),
                        observed: self.map_result(*observed),
                    },
                    AbstractAtomicEvent::CompareExchangeOnce {
                        location,
                        success,
                        failure,
                        expected,
                        replacement,
                        outcome,
                        custody,
                    } => AbstractAtomicEvent::CompareExchangeOnce {
                        location: map_loc(location),
                        success: *success,
                        failure: *failure,
                        expected: self.map_value(*expected),
                        replacement: self.map_value(*replacement),
                        outcome: self.map_op_result(outcome),
                        custody: *custody,
                    },
                    AbstractAtomicEvent::Fence { ordering } => AbstractAtomicEvent::Fence {
                        ordering: *ordering,
                    },
                };
                AbstractOperation::AtomicEvent {
                    psi_operation: self.map_op(*psi_operation),
                    event: mapped_event,
                    resident_obligation: *resident_obligation,
                    reads_from: reads_from.as_ref().map(|e| self.map_atomic_edge(e)),
                    modification_after: modification_after
                        .as_ref()
                        .map(|e| self.map_atomic_edge(e)),
                }
            }
            AbstractOperation::EstablishCase {
                psi_operation,
                result,
                result_case,
                fields,
            } => AbstractOperation::EstablishCase {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                result_case: *result_case,
                fields: self.map_record_fields(fields),
            },
            AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation,
                result,
                left,
                right,
                capacity_obligation,
            } => AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                left: self.map_byte_seq_operand(left),
                right: self.map_byte_seq_operand(right),
                capacity_obligation: *capacity_obligation,
            },
            AbstractOperation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                structural_type,
                bytes,
                qualifications,
            } => {
                let mut p = *place;
                p.id = self.map_fresh_place(place.id);
                AbstractOperation::EstablishByteSequenceLiteral {
                    psi_operation: self.map_op(*psi_operation),
                    place: p,
                    structural_type: structural_type.clone(),
                    bytes: bytes.clone(),
                    qualifications: qualifications.clone(),
                }
            }
            AbstractOperation::EstablishTrivialAffineLocal {
                psi_operation,
                place,
                structural_type,
            } => {
                let mut p = *place;
                p.id = self.map_fresh_place(place.id);
                AbstractOperation::EstablishTrivialAffineLocal {
                    psi_operation: self.map_op(*psi_operation),
                    place: p,
                    structural_type: structural_type.clone(),
                }
            }
            AbstractOperation::EstablishZeroedStructural {
                psi_operation,
                result,
            } => AbstractOperation::EstablishZeroedStructural {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
            },
            AbstractOperation::EstablishStructuralLocal {
                psi_operation,
                result,
            } => AbstractOperation::EstablishStructuralLocal {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
            },
            AbstractOperation::EstablishRecord {
                psi_operation,
                result,
                instantiated,
                fields,
            } => AbstractOperation::EstablishRecord {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                instantiated: instantiated.clone(),
                fields: self.map_record_fields(fields),
            },
            AbstractOperation::CallStructural {
                psi_operation,
                suspension_crossing,
                callee,
                opening,
                arguments,
                structural_arguments,
                claim_transfers,
                result,
                requirement_obligations,
                crash_continuations,
            } => AbstractOperation::CallStructural {
                psi_operation: self.map_op(*psi_operation),
                suspension_crossing: *suspension_crossing,
                callee: match callee {
                    AbstractCallTarget::Machine(m) => AbstractCallTarget::Machine(*m),
                    AbstractCallTarget::Callable { callee, contract } => {
                        AbstractCallTarget::Callable {
                            callee: self.map_value(*callee),
                            contract: *contract,
                        }
                    }
                },
                opening: opening.clone(),
                arguments: arguments.iter().map(|v| self.map_value(*v)).collect(),
                structural_arguments: structural_arguments
                    .iter()
                    .map(|a| self.map_structural_arg(a))
                    .collect(),
                claim_transfers: claim_transfers.clone(),
                result: match result {
                    AbstractStructuralCallResult::Unit => AbstractStructuralCallResult::Unit,
                    AbstractStructuralCallResult::Scalar(r) => {
                        AbstractStructuralCallResult::Scalar(self.map_result(*r))
                    }
                    AbstractStructuralCallResult::Structural {
                        result,
                        selected_evidence,
                    } => AbstractStructuralCallResult::Structural {
                        result: self.map_op_result(result),
                        selected_evidence: selected_evidence.clone(),
                    },
                },
                requirement_obligations: requirement_obligations.clone(),
                crash_continuations: crash_continuations.clone(),
            },
            AbstractOperation::SelectMachine {
                psi_operation,
                result,
                descriptor,
            } => AbstractOperation::SelectMachine {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_result(*result),
                descriptor: *descriptor,
            },
            AbstractOperation::RegisterAccess {
                psi_operation,
                service,
                event,
                result,
            } => {
                let mapped_event = match event {
                    RegisterAccessEvent::CpuPause => RegisterAccessEvent::CpuPause,
                    RegisterAccessEvent::PrefetchRead { source, streaming } => {
                        RegisterAccessEvent::PrefetchRead {
                            source: self.map_fresh_place(*source),
                            streaming: *streaming,
                        }
                    }
                    RegisterAccessEvent::MemoryFence { kind } => {
                        RegisterAccessEvent::MemoryFence { kind: *kind }
                    }
                    RegisterAccessEvent::CpuFeatureProbe(f) => {
                        RegisterAccessEvent::CpuFeatureProbe(*f)
                    }
                    RegisterAccessEvent::TimeStampCounterRead => {
                        RegisterAccessEvent::TimeStampCounterRead
                    }
                    RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. }
                    | RegisterAccessEvent::ModelSpecificEntryWrite { .. } => {
                        unreachable!("privileged register access rejected before inlining")
                    }
                };
                AbstractOperation::RegisterAccess {
                    psi_operation: self.map_op(*psi_operation),
                    service: *service,
                    event: mapped_event,
                    result: result.map(|r| self.map_result(r)),
                }
            }
            AbstractOperation::Call {
                psi_operation,
                suspension_crossing,
                result,
                scalar_type,
                callee,
                arguments,
                requirement_obligations,
                crash_continuations,
            } => AbstractOperation::Call {
                psi_operation: self.map_op(*psi_operation),
                suspension_crossing: *suspension_crossing,
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                callee: *callee,
                arguments: arguments.iter().map(|v| self.map_value(*v)).collect(),
                requirement_obligations: requirement_obligations.clone(),
                crash_continuations: crash_continuations.clone(),
            },
            AbstractOperation::IntegerConstant {
                psi_operation,
                observed,
                result,
                scalar_type,
                value,
            } => AbstractOperation::IntegerConstant {
                psi_operation: self.map_op(*psi_operation),
                observed: observed.as_ref().map(|a| self.map_structural_arg(a)),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                value: *value,
            },
            AbstractOperation::IeeeFloatConstant {
                psi_operation,
                result,
                value,
            } => AbstractOperation::IeeeFloatConstant {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                value: *value,
            },
            AbstractOperation::FloatResultPolicy {
                psi_operation,
                result,
                format,
                policy,
            } => {
                let mut policy = *policy;
                policy.map_operands(&mut |v| self.map_value(v));
                AbstractOperation::FloatResultPolicy {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_value(*result),
                    format: *format,
                    policy,
                }
            }
            AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                psi_operation,
                result,
                format,
                left,
                right,
                addend,
            } => AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                format: *format,
                left: self.map_value(*left),
                right: self.map_value(*right),
                addend: self.map_value(*addend),
            },
            AbstractOperation::IeeeFloatCompare {
                psi_operation,
                result,
                result_type,
                comparison,
                format,
                left,
                right,
            } => AbstractOperation::IeeeFloatCompare {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                comparison: *comparison,
                format: *format,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::BooleanConstant {
                psi_operation,
                result,
                result_type,
                value,
            } => AbstractOperation::BooleanConstant {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                value: *value,
            },
            AbstractOperation::StructuralScalarFieldRead {
                psi_operation,
                result,
                source,
                path,
                field,
            } => {
                let (source, path) = self.map_place_and_canonical_path(*source, path);
                AbstractOperation::StructuralScalarFieldRead {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_result(*result),
                    source,
                    path,
                    field: *field,
                }
            }
            AbstractOperation::BooleanNot {
                psi_operation,
                result,
                result_type,
                operand,
            } => AbstractOperation::BooleanNot {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::BooleanEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::BooleanEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerLessThan {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerLessThan {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerLessOrEqual {
                psi_operation,
                result,
                result_type,
                left,
                right,
            } => AbstractOperation::IntegerLessOrEqual {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                result_type: *result_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseNot {
                psi_operation,
                result,
                scalar_type,
                operand,
            } => AbstractOperation::IntegerBitwiseNot {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerBitOp {
                psi_operation,
                result,
                scalar_type,
                operation,
                operand,
            } => AbstractOperation::IntegerBitOp {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                operation: *operation,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerWiden {
                psi_operation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::IntegerWiden {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerExactCast {
                psi_operation,
                obligation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::IntegerExactCast {
                psi_operation: self.map_op(*psi_operation),
                obligation: *obligation,
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::ScalarRepresentationView {
                psi_operation,
                result,
                source_type,
                target_type,
                operand,
            } => AbstractOperation::ScalarRepresentationView {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                source_type: *source_type,
                target_type: *target_type,
                operand: self.map_value(*operand),
            },
            AbstractOperation::IntegerBitwiseAnd {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseAnd {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseOr {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseOr {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerBitwiseXor {
                psi_operation,
                result,
                scalar_type,
                left,
                right,
            } => AbstractOperation::IntegerBitwiseXor {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::IntegerShift {
                psi_operation,
                result,
                value_type,
                count_type,
                policy,
                direction,
                value,
                count,
            } => AbstractOperation::IntegerShift {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                value_type: *value_type,
                count_type: *count_type,
                policy: *policy,
                direction: *direction,
                value: self.map_value(*value),
                count: self.map_value(*count),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation,
                result,
                scalar_type,
                arithmetic,
                left,
                right,
            } => AbstractOperation::IntegerArithmetic {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_value(*result),
                scalar_type: *scalar_type,
                arithmetic: *arithmetic,
                left: self.map_value(*left),
                right: self.map_value(*right),
            },
            AbstractOperation::TrappingInteger {
                psi_operation,
                result,
                scalar_type,
                operand_type,
                operation,
            } => {
                let mapped_op = match *operation {
                    TrappingIntegerOperation::Add { left, right } => {
                        TrappingIntegerOperation::Add {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Subtract { left, right } => {
                        TrappingIntegerOperation::Subtract {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Multiply { left, right } => {
                        TrappingIntegerOperation::Multiply {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Divide { left, right } => {
                        TrappingIntegerOperation::Divide {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::Remainder { left, right } => {
                        TrappingIntegerOperation::Remainder {
                            left: self.map_value(left),
                            right: self.map_value(right),
                        }
                    }
                    TrappingIntegerOperation::ShiftLeft { value, count } => {
                        TrappingIntegerOperation::ShiftLeft {
                            value: self.map_value(value),
                            count: self.map_value(count),
                        }
                    }
                    TrappingIntegerOperation::ShiftRight { value, count } => {
                        TrappingIntegerOperation::ShiftRight {
                            value: self.map_value(value),
                            count: self.map_value(count),
                        }
                    }
                    TrappingIntegerOperation::Convert { operand } => {
                        TrappingIntegerOperation::Convert {
                            operand: self.map_value(operand),
                        }
                    }
                };
                AbstractOperation::TrappingInteger {
                    psi_operation: self.map_op(*psi_operation),
                    result: self.map_value(*result),
                    scalar_type: *scalar_type,
                    operand_type: *operand_type,
                    operation: mapped_op,
                }
            }
            AbstractOperation::Jump {
                psi_edge,
                target,
                bindings,
                structural_bindings,
                cleanup_actions,
            } => AbstractOperation::Jump {
                psi_edge: self.map_edge(*psi_edge),
                target: self.map_block(*target),
                bindings: self.map_bindings(bindings),
                structural_bindings: self.map_structural_bindings(structural_bindings),
                cleanup_actions: self.map_cleanup_actions(cleanup_actions),
            },
            AbstractOperation::Conditional {
                condition,
                when_true,
                when_false,
            } => AbstractOperation::Conditional {
                condition: self.map_value(*condition),
                when_true: self.map_successor(when_true),
                when_false: self.map_successor(when_false),
            },
            AbstractOperation::StructuralCase {
                psi_block,
                source,
                path,
                cases,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::StructuralCase {
                    psi_block: self.map_block(*psi_block),
                    source,
                    path,
                    cases: cases
                        .iter()
                        .map(|c| AbstractStructuralCaseSuccessor {
                            psi_edge: self.map_edge(c.psi_edge),
                            target: self.map_block(c.target),
                            case: c.case,
                            payloads: c
                                .payloads
                                .iter()
                                .map(|p| {
                                    let mut out = *p;
                                    out.parameter = self.map_value(p.parameter);
                                    out
                                })
                                .collect(),
                            structural_bindings: self
                                .map_structural_bindings(&c.structural_bindings),
                            cleanup_actions: self.map_cleanup_actions(&c.cleanup_actions),
                        })
                        .collect(),
                }
            }
            AbstractOperation::EstablishAccessReference {
                psi_operation,
                result,
                source,
                correspondence,
            } => AbstractOperation::EstablishAccessReference {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                correspondence: correspondence.clone(),
            },
            AbstractOperation::BorrowAt {
                psi_operation,
                result,
                address,
                element_count,
            } => AbstractOperation::BorrowAt {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                address: self.map_value(*address),
                element_count: element_count.map(|v| self.map_value(v)),
            },
            AbstractOperation::UpgradeMutability {
                psi_operation,
                result,
                source,
            } => AbstractOperation::UpgradeMutability {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
            },
            AbstractOperation::EstablishReference {
                psi_operation,
                result,
                source,
                storage,
            } => AbstractOperation::EstablishReference {
                psi_operation: self.map_op(*psi_operation),
                result: self.map_op_result(result),
                source: self.map_structural_arg(source),
                storage: storage.map(|mut view| {
                    view.byte_offset = self.map_value(view.byte_offset);
                    if let Some((ref mut window_end, _)) = view.window_end {
                        *window_end = self.map_value(*window_end);
                    }
                    view
                }),
            },
            AbstractOperation::ReleaseReference {
                psi_operation,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::ReleaseReference {
                    psi_operation: self.map_op(*psi_operation),
                    source,
                    path,
                }
            }
            AbstractOperation::EliminateEmpty {
                psi_edge,
                source,
                path,
            } => {
                let (source, path) = self.map_place_and_path(*source, path);
                AbstractOperation::EliminateEmpty {
                    psi_edge: self.map_edge(*psi_edge),
                    source,
                    path,
                }
            }
            AbstractOperation::InvokeNoNormal {
                psi_edge,
                callee,
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            } => AbstractOperation::InvokeNoNormal {
                psi_edge: self.map_edge(*psi_edge),
                callee: *callee,
                arguments: arguments.iter().map(|v| self.map_value(*v)).collect(),
                structural_arguments: structural_arguments
                    .iter()
                    .map(|a| self.map_structural_arg(a))
                    .collect(),
                claim_transfers: claim_transfers.clone(),
                requirement_obligations: requirement_obligations.clone(),
                crash_continuations: crash_continuations.clone(),
            },
            AbstractOperation::Crash {
                psi_edge,
                cause,
                site_guard,
                frontier_lower_bound,
            } => AbstractOperation::Crash {
                psi_edge: self.map_edge(*psi_edge),
                cause: *cause,
                site_guard: site_guard.clone(),
                frontier_lower_bound: frontier_lower_bound.clone(),
            },
            AbstractOperation::Return { .. }
            | AbstractOperation::ReturnUnit { .. }
            | AbstractOperation::ReturnStructural { .. }
            | AbstractOperation::EstablishActivationClaim { .. }
            | AbstractOperation::ReleaseActivationClaim { .. }
            | AbstractOperation::SplitActivationClaim { .. }
            | AbstractOperation::MergeActivationClaim { .. }
            | AbstractOperation::EstablishNativeCodeLayout { .. }
            | AbstractOperation::ActivateTaskRegister { .. }
            | AbstractOperation::ReloadSegmentDescriptors { .. }
            | AbstractOperation::ReadSegmentSelector { .. }
            | AbstractOperation::ReadTaskRegister { .. }
            | AbstractOperation::GlobalDescriptorTable { .. }
            | AbstractOperation::FxState { .. }
            | AbstractOperation::BoundaryCall { .. }
            | AbstractOperation::PortWrite { .. }
            | AbstractOperation::ExternalCompletion { .. }
            | AbstractOperation::PrivilegeExit { .. } => {
                unreachable!("return or disallowed operation reached map_operation")
            }
        }
    }
}

enum CallOutcome {
    Unit,
    Scalar {
        value: ValueId,
        scalar_type: ScalarType,
    },
    Structural {
        call_op: OperationId,
        result: StructuralOperationResult,
    },
}

fn inline_call_site(
    caller: &mut AbstractFunction,
    block_idx: usize,
    op_idx: usize,
    callee: &AbstractFunction,
    caller_roots: &mut DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
    alloc: &mut IdAllocator,
) -> Option<isize> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only Call and StructuralCall operations can be spliced as inlined calls"
    )]
    let (scalar_args, structural_args, outcome) = match &caller.blocks[block_idx].operations[op_idx]
    {
        AbstractOperation::Call {
            result,
            scalar_type,
            arguments,
            ..
        } => (
            arguments.clone(),
            Vec::new(),
            CallOutcome::Scalar {
                value: *result,
                scalar_type: *scalar_type,
            },
        ),
        AbstractOperation::CallStructural {
            psi_operation,
            arguments,
            structural_arguments,
            result,
            ..
        } => {
            let outcome = match result {
                AbstractStructuralCallResult::Unit => CallOutcome::Unit,
                AbstractStructuralCallResult::Scalar(res) => CallOutcome::Scalar {
                    value: res.value,
                    scalar_type: res.scalar_type,
                },
                AbstractStructuralCallResult::Structural { result, .. } => {
                    CallOutcome::Structural {
                        call_op: *psi_operation,
                        result: result.clone(),
                    }
                }
            };
            (arguments.clone(), structural_arguments.clone(), outcome)
        }
        _ => return None,
    };

    let scalar_result_pinned = matches!(
        &outcome,
        CallOutcome::Scalar { value, .. } if value_pinned_by_boundary_evidence(caller, *value)
    );
    let single_block_splice = !scalar_result_pinned
        && callee.blocks.len() == 1
        && match callee.blocks[0].operations.last() {
            Some(AbstractOperation::Return {
                cleanup_actions, ..
            })
            | Some(AbstractOperation::ReturnUnit {
                cleanup_actions, ..
            })
            | Some(AbstractOperation::ReturnStructural {
                cleanup_actions, ..
            }) => cleanup_actions.is_empty(),
            _ => false,
        };

    let direct_return_place: Option<(PlaceId, OperationId)> = if single_block_splice {
        if let (
            CallOutcome::Structural { .. },
            Some(AbstractOperation::ReturnStructural { source, .. }),
        ) = (&outcome, callee.blocks[0].operations.last())
        {
            let is_param = callee
                .structural_parameters
                .iter()
                .any(|p| p.place == *source);
            if !is_param {
                callee.blocks[0].operations.iter().find_map(|op| {
                    operation_structural_result(op)
                        .filter(|(_, res)| res.place == *source)
                        .map(|(op_id, _)| (*source, op_id))
                })
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };

    let mut value_map: DenseIdMap<ValueId, ValueId> = DenseIdMap::new();
    for (param, &arg) in callee.parameters.iter().zip(&scalar_args) {
        value_map.insert(param.value, arg);
    }

    let mut place_map: DenseIdMap<PlaceId, PlaceSubst> = DenseIdMap::new();
    for (param, arg) in callee.structural_parameters.iter().zip(&structural_args) {
        place_map.insert(
            param.place,
            PlaceSubst::CallerArg {
                arg: arg.clone(),
                root: caller_roots.get(&arg.place).cloned(),
            },
        );
    }
    if let (
        CallOutcome::Structural {
            result: caller_res, ..
        },
        Some((callee_ret_place, _)),
    ) = (&outcome, direct_return_place)
    {
        place_map.insert(callee_ret_place, PlaceSubst::Fresh(caller_res.place));
    }

    let mut op_map: DenseIdMap<OperationId, OperationId> = DenseIdMap::new();
    let mut edge_map: DenseIdMap<EdgeId, EdgeId> = DenseIdMap::new();
    let mut block_map: DenseIdMap<BlockId, BlockId> = DenseIdMap::new();
    let mut new_window_roots: DenseIdMap<PlaceId, StructuralWindowRoot> = DenseIdMap::new();

    let caller_block_id = caller.blocks[block_idx].block;
    if single_block_splice {
        block_map.insert(callee.blocks[0].block, caller_block_id);
    } else {
        for block in &callee.blocks {
            let fresh_block = alloc.alloc_block();
            block_map.insert(block.block, fresh_block);
            let (origin_machine, origin_block) = callee
                .inlined_origins
                .resolve_block(callee.machine, block.block);
            caller.inlined_origins.blocks.push(InlinedBlockOrigin {
                block: fresh_block,
                origin_machine,
                origin_block,
            });
        }
    }

    for block in &callee.blocks {
        let mapped_block = *block_map.get(&block.block).expect("remapped block");
        for p in &block.parameters {
            if !value_map.contains_key(&p.value) {
                value_map.insert(p.value, alloc.alloc_value());
            }
        }
        for p in &block.structural_parameters {
            let fresh = match place_map.get(&p.place) {
                Some(PlaceSubst::Fresh(f)) => *f,
                Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                None => {
                    let f = alloc.alloc_place();
                    place_map.insert(p.place, PlaceSubst::Fresh(f));
                    f
                }
            };
            let mut remapped_param = p.clone();
            remapped_param.place = fresh;
            let root = if p.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: mapped_block,
                    parameter: remapped_param,
                }
            } else {
                StructuralWindowRoot::Parameter(remapped_param)
            };
            new_window_roots.insert(fresh, root);
        }
        for op in &block.operations {
            if let Some(op_id) = op.psi_operation() {
                let fresh_op = alloc.alloc_op();
                op_map.insert(op_id, fresh_op);
                let (origin_machine, origin_operation) = callee
                    .inlined_origins
                    .resolve_operation(callee.machine, op_id);
                caller
                    .inlined_origins
                    .operations
                    .push(InlinedOperationOrigin {
                        operation: fresh_op,
                        origin_machine,
                        origin_operation,
                    });
            }
            if let Some((val, _)) = optimization_unit::operation_definition(op)
                && !value_map.contains_key(&val)
            {
                value_map.insert(val, alloc.alloc_value());
            }
            if let Some((op_id, res)) = operation_structural_result(op) {
                let fresh_place = match place_map.get(&res.place) {
                    Some(PlaceSubst::Fresh(f)) => *f,
                    Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                    None => {
                        let f = alloc.alloc_place();
                        place_map.insert(res.place, PlaceSubst::Fresh(f));
                        f
                    }
                };
                let mut remapped_res = res.clone();
                remapped_res.place = fresh_place;
                new_window_roots.insert(
                    fresh_place,
                    StructuralWindowRoot::OwnedResult {
                        producer: *op_map.get(&op_id).expect("remapped op"),
                        result: remapped_res,
                    },
                );
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only terminator operations carry Psi edges to remap"
            )]
            match op {
                AbstractOperation::EstablishByteSequenceLiteral { place, .. }
                | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
                    if !place_map.contains_key(&place.id) {
                        place_map.insert(place.id, PlaceSubst::Fresh(alloc.alloc_place()));
                    }
                }
                AbstractOperation::ReturnStructural {
                    psi_edge,
                    trivial_affine_locals,
                    ..
                } => {
                    let fresh_edge = alloc.alloc_edge();
                    edge_map.insert(*psi_edge, fresh_edge);
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                        edge: fresh_edge,
                        origin_machine,
                        origin_edge,
                    });
                    for (local_op, place, _) in trivial_affine_locals {
                        let fresh_op = alloc.alloc_op();
                        op_map.insert(*local_op, fresh_op);
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *local_op);
                        caller
                            .inlined_origins
                            .operations
                            .push(InlinedOperationOrigin {
                                operation: fresh_op,
                                origin_machine,
                                origin_operation,
                            });
                        if !place_map.contains_key(&place.id) {
                            place_map.insert(place.id, PlaceSubst::Fresh(alloc.alloc_place()));
                        }
                    }
                }
                AbstractOperation::Jump { psi_edge, .. }
                | AbstractOperation::Return { psi_edge, .. }
                | AbstractOperation::ReturnUnit { psi_edge, .. }
                | AbstractOperation::EliminateEmpty { psi_edge, .. }
                | AbstractOperation::InvokeNoNormal { psi_edge, .. }
                | AbstractOperation::Crash { psi_edge, .. } => {
                    let fresh_edge = alloc.alloc_edge();
                    edge_map.insert(*psi_edge, fresh_edge);
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                        edge: fresh_edge,
                        origin_machine,
                        origin_edge,
                    });
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for e in [when_true.psi_edge, when_false.psi_edge] {
                        let fresh_edge = alloc.alloc_edge();
                        edge_map.insert(e, fresh_edge);
                        let (origin_machine, origin_edge) =
                            callee.inlined_origins.resolve_edge(callee.machine, e);
                        caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    for c in cases {
                        let fresh_edge = alloc.alloc_edge();
                        edge_map.insert(c.psi_edge, fresh_edge);
                        let (origin_machine, origin_edge) = callee
                            .inlined_origins
                            .resolve_edge(callee.machine, c.psi_edge);
                        caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    let call_site_op = caller.blocks[block_idx].operations[op_idx].psi_operation();
    let mut caller_obligation_origins = Vec::new();
    if let Some(call_op) = call_site_op {
        for arg in &structural_args {
            for seg in &arg.path {
                if let StructuralPathSegment::RuntimeIndex { obligation, .. } = seg
                    && !caller_obligation_origins
                        .iter()
                        .any(|(obl, _)| obl == obligation)
                {
                    let resolved = caller.inlined_origins.resolve_obligation_unsorted(
                        caller.machine,
                        call_op,
                        *obligation,
                    );
                    caller_obligation_origins.push((*obligation, resolved));
                }
            }
        }
    }

    for row in &callee.inlined_origins.obligations {
        if let Some(&fresh_op) = op_map.get(&row.operation) {
            caller
                .inlined_origins
                .obligations
                .push(InlinedObligationOrigin {
                    operation: fresh_op,
                    obligation: row.obligation,
                    origin_machine: row.origin_machine,
                    origin_operation: row.origin_operation,
                    origin_obligation: row.origin_obligation,
                });
        }
    }

    let remapper = Remapper {
        structural_types,
        value_map,
        place_map,
        op_map,
        edge_map,
        block_map,
        new_window_roots,
        caller_obligation_origins,
        current_op: Cell::new(None),
        next_obligation: Cell::new(alloc.next_obligation),
        emitted_obligation_origins: RefCell::new(Vec::new()),
    };

    if single_block_splice {
        let callee_block = &callee.blocks[0];
        let body_len = callee_block.operations.len() - 1;
        let mut spliced_ops: Vec<AbstractOperation> = Vec::with_capacity(body_len + 2);
        for op in &callee_block.operations[..body_len] {
            spliced_ops.push(remapper.map_operation(op));
        }

        let mut scalar_subst: Option<(ValueId, ValueId)> = None;
        let mut producer_subst: Option<(OperationId, StructuralWindowRoot)> = None;

        match (callee_block.operations.last().unwrap(), &outcome) {
            (
                AbstractOperation::Return { value, .. },
                CallOutcome::Scalar {
                    value: call_res, ..
                },
            ) => {
                scalar_subst = Some((*call_res, remapper.map_value(*value)));
            }
            (AbstractOperation::ReturnUnit { .. }, CallOutcome::Unit) => {}
            (
                AbstractOperation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    ..
                },
                CallOutcome::Structural { call_op, result },
            ) => {
                for (local_op, place, ty) in trivial_affine_locals {
                    let mut p = *place;
                    p.id = remapper.map_fresh_place(place.id);
                    spliced_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                        psi_operation: remapper.map_op(*local_op),
                        place: p,
                        structural_type: ty.clone(),
                    });
                }
                if let Some((_, callee_def_op)) = direct_return_place {
                    let new_def_op = remapper.map_op(callee_def_op);
                    let new_root = StructuralWindowRoot::OwnedResult {
                        producer: new_def_op,
                        result: result.clone(),
                    };
                    producer_subst = Some((*call_op, new_root));
                } else {
                    let move_source = remapper.map_structural_arg(&StructuralArgument {
                        place: *source,
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    });
                    spliced_ops.push(AbstractOperation::MoveStructuralValue {
                        psi_operation: *call_op,
                        result: result.clone(),
                        source: move_source,
                        package_storage_type: None,
                    });
                }
            }
            _ => return None,
        }

        let spliced_len = spliced_ops.len();
        alloc.next_obligation = remapper.next_obligation.get();
        caller
            .inlined_origins
            .obligations
            .extend(remapper.emitted_obligation_origins.into_inner());
        caller.blocks[block_idx]
            .operations
            .splice(op_idx..=op_idx, spliced_ops);

        for operation in &caller.blocks[block_idx].operations[op_idx..op_idx + spliced_len] {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                caller_roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
        if let Some((old_val, new_val)) = scalar_subst {
            substitute_caller_value(caller, old_val, new_val);
        }
        if let Some((old_producer, new_root)) = producer_subst {
            if let CallOutcome::Structural { result, .. } = &outcome {
                caller_roots.insert(result.place, new_root.clone());
            }
            substitute_caller_producer(caller, old_producer, &new_root);
        }
        return Some(spliced_len as isize - 1);
    }

    let cont_block_id = alloc.alloc_block();
    let entry_jump_edge = alloc.alloc_edge();
    let callee_entry_block_id = remapper.map_block(callee.entry);

    let mut cont_parameters: Vec<AbstractParameter> = Vec::new();
    let mut cont_structural_parameters: Vec<StructuralParameterDeclaration> = Vec::new();
    let mut producer_subst: Option<(OperationId, StructuralWindowRoot)> = None;

    match &outcome {
        CallOutcome::Unit => {}
        CallOutcome::Scalar { value, scalar_type } => {
            cont_parameters.push(AbstractParameter {
                value: *value,
                scalar_type: *scalar_type,
            });
        }
        CallOutcome::Structural { call_op, result } => {
            let cont_param = StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                access: StructuralAccess::Owned,
                multiplicity: result.multiplicity,
                qualifications: result.qualifications.clone(),
                projected_qualifications: result.projected_qualifications.clone(),
                additional_input_qualifications: Vec::new(),
            };
            producer_subst = Some((
                *call_op,
                StructuralWindowRoot::OwnedBlockParameter {
                    block: cont_block_id,
                    parameter: cont_param.clone(),
                },
            ));
            cont_structural_parameters.push(cont_param);
        }
    }

    let mut tail_ops = caller.blocks[block_idx].operations.split_off(op_idx + 1);
    caller.blocks[block_idx].operations.pop();
    caller.blocks[block_idx]
        .operations
        .push(AbstractOperation::Jump {
            psi_edge: entry_jump_edge,
            target: callee_entry_block_id,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        });

    if let Some(AbstractOperation::StructuralCase { psi_block, .. }) = tail_ops.last_mut()
        && *psi_block == caller_block_id
    {
        let (origin_machine, origin_block) = caller
            .inlined_origins
            .resolve_block(caller.machine, caller_block_id);
        *psi_block = cont_block_id;
        caller.inlined_origins.blocks.push(InlinedBlockOrigin {
            block: cont_block_id,
            origin_machine,
            origin_block,
        });
    }

    let mut new_blocks: Vec<AbstractBlock> = Vec::with_capacity(callee.blocks.len() + 1);
    for callee_block in &callee.blocks {
        let mapped_block_id = remapper.map_block(callee_block.block);
        let mapped_params: Vec<AbstractParameter> = callee_block
            .parameters
            .iter()
            .map(|p| AbstractParameter {
                value: remapper.map_value(p.value),
                scalar_type: p.scalar_type,
            })
            .collect();
        let mapped_structural_params: Vec<StructuralParameterDeclaration> = callee_block
            .structural_parameters
            .iter()
            .map(|p| {
                let mut out = p.clone();
                out.place = remapper.map_fresh_place(p.place);
                out
            })
            .collect();
        let mut mapped_ops: Vec<AbstractOperation> =
            Vec::with_capacity(callee_block.operations.len() + 2);
        let body_len = callee_block.operations.len().saturating_sub(1);
        for op in &callee_block.operations[..body_len] {
            mapped_ops.push(remapper.map_operation(op));
        }
        if let Some(term) = callee_block.operations.last() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "all non-return operations are remapped verbatim via exhaustive Remapper::map_operation"
            )]
            match term {
                AbstractOperation::Return {
                    psi_edge,
                    value,
                    cleanup_actions,
                    ..
                } => {
                    let bindings = match &outcome {
                        CallOutcome::Scalar {
                            value: call_res,
                            scalar_type,
                        } => vec![ValueBinding {
                            parameter: *call_res,
                            argument: remapper.map_value(*value),
                            scalar_type: *scalar_type,
                        }],
                        CallOutcome::Unit | CallOutcome::Structural { .. } => Vec::new(),
                    };
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_block_id,
                        bindings,
                        structural_bindings: Vec::new(),
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                AbstractOperation::ReturnUnit {
                    psi_edge,
                    cleanup_actions,
                } => {
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_block_id,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                AbstractOperation::ReturnStructural {
                    psi_edge,
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    for (local_op, place, ty) in trivial_affine_locals {
                        let mut p = *place;
                        p.id = remapper.map_fresh_place(place.id);
                        mapped_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                            psi_operation: remapper.map_op(*local_op),
                            place: p,
                            structural_type: ty.clone(),
                        });
                    }
                    let structural_bindings = match &outcome {
                        CallOutcome::Structural { result, .. } => vec![AbstractStructuralBinding {
                            parameter: result.place,
                            argument: remapper.map_structural_arg(&StructuralArgument {
                                place: *source,
                                path: Vec::new(),
                                access: StructuralAccess::Owned,
                            }),
                        }],
                        CallOutcome::Unit | CallOutcome::Scalar { .. } => Vec::new(),
                    };
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_block_id,
                        bindings: Vec::new(),
                        structural_bindings,
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                other => {
                    mapped_ops.push(remapper.map_operation(other));
                }
            }
        }
        new_blocks.push(AbstractBlock {
            block: mapped_block_id,
            structural_parameters: mapped_structural_params,
            parameters: mapped_params,
            operations: mapped_ops,
        });
    }

    new_blocks.push(AbstractBlock {
        block: cont_block_id,
        structural_parameters: cont_structural_parameters,
        parameters: cont_parameters,
        operations: tail_ops,
    });

    let prev_blocks = caller.blocks.len();
    let new_ops: usize = new_blocks.iter().map(|b| b.operations.len()).sum();
    let prev_tail_len = new_blocks.last().map_or(0, |b| b.operations.len());
    let op_delta = new_ops as isize - prev_tail_len as isize;
    caller.blocks.extend(new_blocks);

    for block in &caller.blocks[prev_blocks..] {
        for param in &block.structural_parameters {
            let root = if param.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: block.block,
                    parameter: param.clone(),
                }
            } else {
                StructuralWindowRoot::Parameter(param.clone())
            };
            caller_roots.insert(param.place, root);
        }
        for operation in &block.operations {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                caller_roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
    }
    alloc.next_obligation = remapper.next_obligation.get();
    caller
        .inlined_origins
        .obligations
        .extend(remapper.emitted_obligation_origins.into_inner());
    if let Some((old_producer, new_root)) = producer_subst {
        if let CallOutcome::Structural { result, .. } = &outcome {
            caller_roots.insert(result.place, new_root.clone());
        }
        substitute_caller_producer(caller, old_producer, &new_root);
    }
    Some(op_delta)
}

fn substitute_caller_producer(
    caller: &mut AbstractFunction,
    old_producer: OperationId,
    new_root: &StructuralWindowRoot,
) {
    let rewrite = |dest: &mut StructuralWindowRoot| {
        if let StructuralWindowRoot::OwnedResult { producer, .. } = dest
            && *producer == old_producer
        {
            *dest = new_root.clone();
        }
    };
    for block in &mut caller.blocks {
        for op in &mut block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only StoreStructuralField, WriteOnlyPrimitiveStore, StructuralScalarFieldStore, and MoveStructuralField hold StructuralWindowRoot"
            )]
            match op {
                AbstractOperation::StoreStructuralField { destination, .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => rewrite(destination),
                _ => {}
            }
        }
    }
}

fn value_pinned_by_boundary_evidence(caller: &AbstractFunction, target: ValueId) -> bool {
    let path_uses_target = |path: &[StructuralPathSegment]| {
        path.iter().any(|seg| {
            matches!(seg, StructuralPathSegment::RuntimeIndex { index, .. } if *index == target)
        })
    };
    for block in &caller.blocks {
        for op in &block.operations {
            if let AbstractOperation::BoundaryCall {
                arguments,
                structural_arguments,
                ..
            }
            | AbstractOperation::ExternalCompletion {
                arguments,
                structural_arguments,
                ..
            } = op
                && (arguments.contains(&target)
                    || structural_arguments
                        .iter()
                        .any(|arg| path_uses_target(&arg.path)))
            {
                return true;
            }
        }
    }
    false
}

fn substitute_caller_value(caller: &mut AbstractFunction, old_val: ValueId, new_val: ValueId) {
    if old_val == new_val {
        return;
    }
    let sub = |v: &mut ValueId| {
        if *v == old_val {
            *v = new_val;
        }
    };
    let sub_path = |path: &mut [StructuralPathSegment]| {
        for seg in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                && *index == old_val
            {
                *index = new_val;
            }
        }
    };
    let sub_arg = |arg: &mut StructuralArgument| {
        sub_path(&mut arg.path);
    };
    let sub_bseq = |operand: &mut ByteSequenceOperand| {
        sub_arg(operand.argument_mut());
        operand.remap_length(&mut |v| if v == old_val { new_val } else { v });
    };
    let sub_fields = |fields: &mut [RecordFieldInitializer]| {
        for f in fields {
            match &mut f.value {
                RecordFieldValue::Uninitialized => {}
                RecordFieldValue::PendingScalar { value }
                | RecordFieldValue::Scalar { value, .. } => {
                    if *value == old_val {
                        *value = new_val;
                    }
                }
                RecordFieldValue::Structural(arg) => sub_arg(arg),
            }
        }
    };
    let sub_bindings = |bindings: &mut [ValueBinding]| {
        for b in bindings {
            if b.argument == old_val {
                b.argument = new_val;
            }
        }
    };
    let sub_sbindings = |bindings: &mut [AbstractStructuralBinding]| {
        for b in bindings {
            sub_arg(&mut b.argument);
        }
    };
    let sub_succ = |succ: &mut AbstractSuccessor| {
        sub_bindings(&mut succ.bindings);
        sub_sbindings(&mut succ.structural_bindings);
    };

    for block in &mut caller.blocks {
        for op in &mut block.operations {
            match op {
                AbstractOperation::EstablishActivationClaim { committed, .. } => sub(committed),
                AbstractOperation::SplitActivationClaim { committed_at, .. } => sub(committed_at),
                AbstractOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    sub_arg(gdt);
                    sub_arg(task_state);
                    sub(selector);
                    sub_arg(scratch);
                }
                AbstractOperation::ReloadSegmentDescriptors {
                    gdt,
                    selector,
                    scratch,
                    ..
                } => {
                    sub_arg(gdt);
                    sub(selector);
                    sub_arg(scratch);
                }
                AbstractOperation::GlobalDescriptorTable { source, .. }
                | AbstractOperation::FxState { source, .. }
                | AbstractOperation::ReleaseActivationClaim { source, .. }
                | AbstractOperation::ByteSequenceLength { source, .. }
                | AbstractOperation::ElementViewLength { source, .. }
                | AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. }
                | AbstractOperation::EstablishAccessReference { source, .. }
                | AbstractOperation::UpgradeMutability { source, .. } => sub_arg(source),
                AbstractOperation::EstablishReference {
                    source, storage, ..
                } => {
                    sub_arg(source);
                    if let Some(view) = storage {
                        sub(&mut view.byte_offset);
                        if let Some((window_end, _)) = &mut view.window_end {
                            sub(window_end);
                        }
                    }
                }
                AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
                    sub_arg(lower);
                    sub_arg(upper);
                }
                AbstractOperation::ObserveStorageLocation { path, .. }
                | AbstractOperation::PrimitiveScalarRead { path, .. }
                | AbstractOperation::StructuralCaseMembership { path, .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { path, .. }
                | AbstractOperation::StructuralByteViewFieldStore { path, .. }
                | AbstractOperation::MoveStructuralField { path, .. }
                | AbstractOperation::ReleaseReference { path, .. }
                | AbstractOperation::EliminateEmpty { path, .. } => sub_path(path),
                AbstractOperation::EstablishScalarArray { elements, .. } => {
                    for e in elements {
                        sub(e);
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for e in elements {
                        sub_arg(e);
                    }
                }
                AbstractOperation::EstablishPrimitiveLocal { value, .. }
                | AbstractOperation::PrimitiveLocalStore { value, .. } => sub(&mut value.value),
                AbstractOperation::ByteSequenceSubslice {
                    source,
                    start,
                    end,
                    length,
                    ..
                }
                | AbstractOperation::ElementViewSubslice {
                    source,
                    start,
                    end,
                    length,
                    ..
                } => {
                    sub_arg(source);
                    sub(start);
                    sub(end);
                    sub(length);
                }
                AbstractOperation::ByteSequenceRead {
                    source,
                    index,
                    length,
                    ..
                } => {
                    sub_arg(source);
                    sub(index);
                    sub(length);
                }
                AbstractOperation::ByteSequencePredicate { operand, .. } => sub_bseq(operand),
                AbstractOperation::ByteSequenceEqual { left, right, .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
                    sub_bseq(left);
                    sub_bseq(right);
                }
                AbstractOperation::ByteSequenceWrite {
                    destination,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_arg(destination);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::StructuralByteSequenceFieldByteStore {
                    path,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::ByteSequenceStore { length, .. } => sub(length),
                AbstractOperation::StructuralByteSequenceFieldStore { path, length, .. } => {
                    sub_path(path);
                    sub(length);
                }
                AbstractOperation::StructuralByteSequenceFieldRead {
                    path,
                    index,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub(index);
                    sub(length);
                }
                AbstractOperation::EstablishElementView { source, region, .. } => {
                    sub_arg(source);
                    match region {
                        ElementViewRegion::WholeCollection => {}
                        ElementViewRegion::WholeRepresentation { source_length, .. } => {
                            sub(source_length);
                        }
                        ElementViewRegion::RepresentationBytes { start, end, .. } => {
                            sub(start);
                            sub(end);
                        }
                    }
                }
                AbstractOperation::ElementViewRead {
                    source,
                    index,
                    length,
                    path,
                    ..
                } => {
                    sub_arg(source);
                    sub(index);
                    sub(length);
                    sub_path(path);
                }
                AbstractOperation::ElementViewWrite {
                    path,
                    destination,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub_arg(destination);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::ElementViewFixedArray { source, length, .. } => {
                    sub_arg(source);
                    sub(length);
                }
                AbstractOperation::WriteOnlyPrimitiveStore { path, value, .. }
                | AbstractOperation::StructuralScalarFieldStore { path, value, .. } => {
                    sub_path(path);
                    sub(&mut value.value);
                }
                AbstractOperation::DecomposeStructuralValue { subject, .. } => sub_arg(subject),
                AbstractOperation::TransformContent {
                    source, parents, ..
                } => {
                    sub_arg(source);
                    for p in parents {
                        sub_arg(p);
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    sub_arg(left);
                    sub_arg(right);
                }
                AbstractOperation::PackedIntegerTernary { a, b, c, .. }
                | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
                    sub_arg(a);
                    sub_arg(b);
                    sub_arg(c);
                }
                AbstractOperation::StructuralLeafCopy { path, .. } => {
                    if let StructuralCopyPath::Ordinary(segs) = path {
                        sub_path(segs);
                    }
                }
                AbstractOperation::StoreStructuralField { path, value, .. } => {
                    sub_path(path);
                    sub_arg(value);
                }
                AbstractOperation::AtomicEvent { event, .. } => match event {
                    AbstractAtomicEvent::Load { location, .. } => sub_path(&mut location.path),
                    AbstractAtomicEvent::Store {
                        location, value, ..
                    }
                    | AbstractAtomicEvent::Swap {
                        location, value, ..
                    } => {
                        sub_path(&mut location.path);
                        sub(value);
                    }
                    AbstractAtomicEvent::ReadModifyWrite {
                        location, operand, ..
                    } => {
                        sub_path(&mut location.path);
                        sub(operand);
                    }
                    AbstractAtomicEvent::CompareExchange {
                        location,
                        expected,
                        replacement,
                        ..
                    }
                    | AbstractAtomicEvent::CompareExchangeOnce {
                        location,
                        expected,
                        replacement,
                        ..
                    } => {
                        sub_path(&mut location.path);
                        sub(expected);
                        sub(replacement);
                    }
                    AbstractAtomicEvent::Fence { .. } => {}
                },
                AbstractOperation::EstablishCase { fields, .. }
                | AbstractOperation::EstablishRecord { fields, .. } => sub_fields(fields),
                AbstractOperation::CallStructural {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    if let AbstractCallTarget::Callable { callee, .. } = callee {
                        sub(callee);
                    }
                    for a in arguments {
                        sub(a);
                    }
                    for s in structural_arguments {
                        sub_arg(s);
                    }
                }
                AbstractOperation::BoundaryCall {
                    arguments,
                    structural_arguments,
                    ..
                }
                | AbstractOperation::InvokeNoNormal {
                    arguments,
                    structural_arguments,
                    ..
                }
                | AbstractOperation::ExternalCompletion {
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    for a in arguments {
                        sub(a);
                    }
                    for s in structural_arguments {
                        sub_arg(s);
                    }
                }
                AbstractOperation::Call { arguments, .. } => {
                    for a in arguments {
                        sub(a);
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::Write { value, .. } => sub(value),
                    RegisterAccessEvent::PortRead { port }
                    | RegisterAccessEvent::PortRead16 { port }
                    | RegisterAccessEvent::PortRead32 { port } => sub(port),
                    RegisterAccessEvent::PortWrite { port, value }
                    | RegisterAccessEvent::PortWrite16 { port, value }
                    | RegisterAccessEvent::PortWrite32 { port, value } => {
                        sub(port);
                        sub(value);
                    }
                    RegisterAccessEvent::ModelSpecificRead { index }
                    | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => sub(index),
                    RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                        sub(index);
                        sub(value);
                    }
                    RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },
                AbstractOperation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed {
                        sub_arg(arg);
                    }
                }
                AbstractOperation::FloatResultPolicy { policy, .. } => {
                    policy.map_operands(&mut |v| if v == old_val { new_val } else { v });
                }
                AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                    left,
                    right,
                    addend,
                    ..
                } => {
                    sub(left);
                    sub(right);
                    sub(addend);
                }
                AbstractOperation::IeeeFloatCompare { left, right, .. }
                | AbstractOperation::BooleanEqual { left, right, .. }
                | AbstractOperation::IntegerEqual { left, right, .. }
                | AbstractOperation::IntegerLessThan { left, right, .. }
                | AbstractOperation::IntegerLessOrEqual { left, right, .. }
                | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
                | AbstractOperation::IntegerBitwiseOr { left, right, .. }
                | AbstractOperation::IntegerBitwiseXor { left, right, .. }
                | AbstractOperation::IntegerArithmetic { left, right, .. } => {
                    sub(left);
                    sub(right);
                }
                AbstractOperation::BooleanNot { operand, .. }
                | AbstractOperation::IntegerBitwiseNot { operand, .. }
                | AbstractOperation::IntegerBitOp { operand, .. }
                | AbstractOperation::IntegerWiden { operand, .. }
                | AbstractOperation::IntegerExactCast { operand, .. }
                | AbstractOperation::ScalarRepresentationView { operand, .. } => sub(operand),
                AbstractOperation::IntegerShift { value, count, .. } => {
                    sub(value);
                    sub(count);
                }
                AbstractOperation::TrappingInteger { operation, .. } => match operation {
                    TrappingIntegerOperation::Add { left, right }
                    | TrappingIntegerOperation::Subtract { left, right }
                    | TrappingIntegerOperation::Multiply { left, right }
                    | TrappingIntegerOperation::Divide { left, right }
                    | TrappingIntegerOperation::Remainder { left, right } => {
                        sub(left);
                        sub(right);
                    }
                    TrappingIntegerOperation::ShiftLeft { value, count }
                    | TrappingIntegerOperation::ShiftRight { value, count } => {
                        sub(value);
                        sub(count);
                    }
                    TrappingIntegerOperation::Convert { operand } => sub(operand),
                },
                AbstractOperation::Jump {
                    bindings,
                    structural_bindings,
                    ..
                } => {
                    sub_bindings(bindings);
                    sub_sbindings(structural_bindings);
                }
                AbstractOperation::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    sub(condition);
                    sub_succ(when_true);
                    sub_succ(when_false);
                }
                AbstractOperation::StructuralCase { path, cases, .. } => {
                    sub_path(path);
                    for c in cases {
                        sub_sbindings(&mut c.structural_bindings);
                    }
                }
                AbstractOperation::Return { value, .. } => sub(value),
                AbstractOperation::BorrowAt {
                    address,
                    element_count,
                    ..
                } => {
                    sub(address);
                    if let Some(c) = element_count {
                        sub(c);
                    }
                }
                AbstractOperation::PrivilegeExit {
                    operands,
                    restored_registers,
                    ..
                } => {
                    for o in operands {
                        sub(o);
                    }
                    if let Some(arg) = restored_registers {
                        sub_arg(arg);
                    }
                }
                AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::Crash { .. } => {}
            }
        }
    }
}

fn cpu_feature_impossible_on_target(
    feature: target::CpuFeature,
    target: target::NativeTarget,
) -> bool {
    match feature {
        target::CpuFeature::X86_64(_) => target.architecture != target::Architecture::X86_64,
        target::CpuFeature::Aarch64(_) => target.architecture != target::Architecture::Aarch64,
    }
}

fn fold_impossible_cpu_feature_probes(
    function: &mut AbstractFunction,
    target: target::NativeTarget,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    if !function.block_entry_claims.is_empty() {
        return false;
    }
    let mut folded_probe = false;
    let mut const_bools: DenseIdMap<ValueId, bool> = DenseIdMap::new();
    for block in &mut function.blocks {
        for operation in &mut block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only CpuFeatureProbe and BooleanConstant feed target-impossible probe folding"
            )]
            match operation {
                AbstractOperation::RegisterAccess {
                    psi_operation,
                    event: RegisterAccessEvent::CpuFeatureProbe(feature),
                    result: Some(res),
                    ..
                } if cpu_feature_impossible_on_target(*feature, target) => {
                    let psi_op = *psi_operation;
                    let result_val = res.value;
                    let result_type = res.scalar_type;
                    *operation = AbstractOperation::BooleanConstant {
                        psi_operation: psi_op,
                        result: result_val,
                        result_type,
                        value: false,
                    };
                    const_bools.insert(result_val, false);
                    folded_probe = true;
                }
                AbstractOperation::BooleanConstant { result, value, .. } => {
                    const_bools.insert(*result, *value);
                }
                _ => {}
            }
        }
    }
    if const_bools.is_empty() {
        return false;
    }
    for _ in 0..4 {
        let mut progressed = false;
        for block in &function.blocks {
            for operation in &block.operations {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "only BooleanNot and BooleanEqual propagate constant boolean probes"
                )]
                match operation {
                    AbstractOperation::BooleanNot {
                        result, operand, ..
                    } => {
                        if !const_bools.contains_key(result)
                            && let Some(&val) = const_bools.get(operand)
                        {
                            const_bools.insert(*result, !val);
                            progressed = true;
                        }
                    }
                    AbstractOperation::BooleanEqual {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        if !const_bools.contains_key(result)
                            && let (Some(&l), Some(&r)) =
                                (const_bools.get(left), const_bools.get(right))
                        {
                            const_bools.insert(*result, l == r);
                            progressed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !progressed {
            break;
        }
    }
    let mut folded_branch = false;
    for block in &mut function.blocks {
        let constant_cond = match block.operations.last() {
            Some(AbstractOperation::Conditional { condition, .. }) => {
                const_bools.get(condition).copied()
            }
            _ => None,
        };
        if let Some(cond) = constant_cond
            && let Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) = block.operations.pop()
        {
            let chosen = if cond { when_true } else { when_false };
            block.operations.push(AbstractOperation::Jump {
                psi_edge: chosen.psi_edge,
                target: chosen.target,
                bindings: chosen.bindings,
                structural_bindings: chosen.structural_bindings,
                cleanup_actions: chosen.cleanup_actions,
            });
            folded_branch = true;
        }
    }
    if !folded_probe && !folded_branch {
        return false;
    }
    if folded_branch {
        let mut block_pos: DenseIdMap<BlockId, usize> = DenseIdMap::new();
        for (idx, block) in function.blocks.iter().enumerate() {
            block_pos.insert(block.block, idx);
        }
        let mut reachable = vec![false; function.blocks.len()];
        let mut worklist = Vec::new();
        if let Some(&entry_idx) = block_pos.get(&function.entry) {
            reachable[entry_idx] = true;
            worklist.push(entry_idx);
        }
        let mut targets = Vec::new();
        while let Some(idx) = worklist.pop() {
            targets.clear();
            block_successor_targets(&function.blocks[idx], &mut targets);
            for target_block in &targets {
                if let Some(&next_idx) = block_pos.get(target_block)
                    && !reachable[next_idx]
                {
                    reachable[next_idx] = true;
                    worklist.push(next_idx);
                }
            }
        }
        if reachable.iter().any(|&keep| !keep) {
            let mut cursor = 0usize;
            function.blocks.retain(|_| {
                let keep = reachable[cursor];
                cursor += 1;
                keep
            });
        }
        merge_trivial_jump_blocks(function);
        if function.blocks.len() > 1 && !function.blocks.is_sorted_by_key(|block| block.block) {
            function.blocks.sort_by_key(|block| block.block);
        }
    }
    function.place_facts = compute_function_place_facts(function, structural_types);
    true
}

/// Collapse `A -> Jump(target: B)` when `B` is not the entry block, has
/// exactly one predecessor (`A`), has no block parameters, and the jump carries
/// no bindings or cleanup actions. Preserves `StructuralCase.psi_block` and
/// `inlined_origins` so terminator obligation resolution remains exact.
fn merge_trivial_jump_blocks(function: &mut AbstractFunction) {
    let block_count = function.blocks.len();
    if block_count <= 1 {
        return;
    }
    let mut pred_counts: DenseIdMap<BlockId, usize> = DenseIdMap::new();
    let mut block_pos: DenseIdMap<BlockId, usize> = DenseIdMap::new();
    for (idx, block) in function.blocks.iter().enumerate() {
        block_pos.insert(block.block, idx);
        match block.operations.last() {
            Some(AbstractOperation::Jump { target, .. }) => {
                let count = pred_counts.get(target).copied().unwrap_or(0) + 1;
                pred_counts.insert(*target, count);
            }
            Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) => {
                for target in [when_true.target, when_false.target] {
                    let count = pred_counts.get(&target).copied().unwrap_or(0) + 1;
                    pred_counts.insert(target, count);
                }
            }
            Some(AbstractOperation::StructuralCase { cases, .. }) => {
                for c in cases {
                    let count = pred_counts.get(&c.target).copied().unwrap_or(0) + 1;
                    pred_counts.insert(c.target, count);
                }
            }
            _ => {}
        }
    }
    let mut removed = vec![false; block_count];
    let mut any_removed = false;
    for pred_idx in 0..block_count {
        if removed[pred_idx] {
            continue;
        }
        loop {
            let pred_block_id = function.blocks[pred_idx].block;
            let succ_target = match function.blocks[pred_idx].operations.last() {
                Some(AbstractOperation::Jump {
                    target,
                    bindings,
                    structural_bindings,
                    cleanup_actions,
                    ..
                }) if bindings.is_empty()
                    && structural_bindings.is_empty()
                    && cleanup_actions.is_empty()
                    && *target != function.entry
                    && *target != pred_block_id
                    && pred_counts.get(target).copied().unwrap_or(0) == 1 =>
                {
                    *target
                }
                _ => break,
            };
            let Some(&succ_idx) = block_pos.get(&succ_target) else {
                break;
            };
            if removed[succ_idx] || succ_idx == pred_idx {
                break;
            }
            let succ = &function.blocks[succ_idx];
            if !succ.parameters.is_empty() || !succ.structural_parameters.is_empty() {
                break;
            }
            let succ_block_id = succ.block;
            let mut succ_ops = std::mem::take(&mut function.blocks[succ_idx].operations);
            removed[succ_idx] = true;
            any_removed = true;
            // If succ's terminator is a `StructuralCase`, update its `psi_block` to `pred_block_id`
            // and preserve its block origin.
            if let Some(AbstractOperation::StructuralCase { psi_block, .. }) = succ_ops.last_mut()
                && *psi_block == succ_block_id
            {
                let (origin_machine, origin_block) = function
                    .inlined_origins
                    .resolve_block(function.machine, succ_block_id);
                *psi_block = pred_block_id;
                function.inlined_origins.blocks.push(InlinedBlockOrigin {
                    block: pred_block_id,
                    origin_machine,
                    origin_block,
                });
            }
            function.blocks[pred_idx].operations.pop();
            function.blocks[pred_idx].operations.extend(succ_ops);
        }
    }
    if any_removed {
        let mut cursor = 0usize;
        function.blocks.retain(|_| {
            let keep = !removed[cursor];
            cursor += 1;
            keep
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support;

    fn element_view_decl(
        names: &mut terminal_psi::TerminalIdentityTableBuilder,
        id: StructuralTypeId,
        element: StructuralTypeId,
        access: Option<StructuralAccess>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity: names.intern("view"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::ElementView { element, access },
        }
    }

    fn primitive_decl(
        names: &mut terminal_psi::TerminalIdentityTableBuilder,
        id: StructuralTypeId,
        scalar: semantic_vocabulary::ScalarType,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity: names.intern("elem"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::PrimitiveScalar(scalar),
        }
    }

    #[test]
    fn call_site_view_descriptor_requires_exact_type_and_access_match() {
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let elem_ty = test_support::ty(1);
        let shared_view_ty = test_support::ty(2);
        let mutable_view_ty = test_support::ty(3);
        let canonical_view_ty = test_support::ty(4);
        let types = vec![
            primitive_decl(
                &mut names,
                elem_ty,
                semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
            ),
            element_view_decl(
                &mut names,
                shared_view_ty,
                elem_ty,
                Some(StructuralAccess::SharedBorrow),
            ),
            element_view_decl(
                &mut names,
                mutable_view_ty,
                elem_ty,
                Some(StructuralAccess::MutableBorrow),
            ),
            element_view_decl(&mut names, canonical_view_ty, elem_ty, None),
        ];

        let make_callee = |param_ty: StructuralTypeId, param_access: StructuralAccess| {
            let mut param = test_support::parameter_at(1, param_ty);
            param.access = param_access;
            test_support::function_with_body(
                vec![param],
                vec![test_support::entry(
                    1,
                    vec![
                        AbstractOperation::StructuralLeafCopy {
                            psi_operation: test_support::op(1),
                            result: test_support::structural_result(
                                test_support::place(2),
                                shared_view_ty,
                            ),
                            source: test_support::place(1),
                            path: StructuralCopyPath::Ordinary(Vec::new()),
                            package_storage_type: None,
                        },
                        AbstractOperation::ReturnUnit {
                            psi_edge: test_support::edge(1),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                )],
            )
        };
        let make_roots = |caller_ty: StructuralTypeId, caller_access: StructuralAccess| {
            let mut param = test_support::parameter_at(10, caller_ty);
            param.access = caller_access;
            let mut roots = DenseIdMap::new();
            roots.insert(
                test_support::place(10),
                StructuralWindowRoot::Parameter(param),
            );
            roots
        };
        let arg = StructuralArgument {
            place: test_support::place(10),
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };

        // Positive: matching descriptor `StructuralTypeId` and access allows inlining.
        let shared_callee = make_callee(shared_view_ty, StructuralAccess::SharedBorrow);
        assert!(call_site_arguments_compatible(
            &shared_callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(shared_view_ty, StructuralAccess::SharedBorrow),
            &types,
        ));

        // Positive 2: mutable `ElementView { access: None }` reborrowed as shared view parameter.
        assert!(call_site_arguments_compatible(
            &shared_callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(canonical_view_ty, StructuralAccess::MutableBorrow),
            &types,
        ));

        // Positive 3: `ElementView { access: Some(MutableBorrow) }` reborrowed as shared view parameter.
        assert!(call_site_arguments_compatible(
            &shared_callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(mutable_view_ty, StructuralAccess::MutableBorrow),
            &types,
        ));

        // Positive 4: canonical `ElementView { access: None }` reborrowed from mutable to shared.
        let canonical_callee = make_callee(canonical_view_ty, StructuralAccess::SharedBorrow);
        assert!(call_site_arguments_compatible(
            &canonical_callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(canonical_view_ty, StructuralAccess::MutableBorrow),
            &types,
        ));

        // Negative 1: shared view must NEVER be passed to a mutable view parameter.
        let mutable_callee = make_callee(mutable_view_ty, StructuralAccess::MutableBorrow);
        let mut_arg = StructuralArgument {
            place: test_support::place(10),
            path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
        };
        assert!(!call_site_arguments_compatible(
            &mutable_callee,
            std::slice::from_ref(&mut_arg),
            None,
            &make_roots(shared_view_ty, StructuralAccess::SharedBorrow),
            &types,
        ));

        // Negative 2: canonical `ElementView { access: None }` with shared caller must not satisfy mutable formal.
        let canonical_mut_callee = make_callee(canonical_view_ty, StructuralAccess::MutableBorrow);
        assert!(!call_site_arguments_compatible(
            &canonical_mut_callee,
            std::slice::from_ref(&mut_arg),
            None,
            &make_roots(canonical_view_ty, StructuralAccess::SharedBorrow),
            &types,
        ));

        // Negative 3: view descriptor with a mismatched element type must still be rejected.
        let other_elem_ty = test_support::ty(5);
        let other_view_ty = test_support::ty(6);
        let mut types_with_other = types.clone();
        types_with_other.push(primitive_decl(
            &mut names,
            other_elem_ty,
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .unwrap(),
            ),
        ));
        types_with_other.push(element_view_decl(
            &mut names,
            other_view_ty,
            other_elem_ty,
            Some(StructuralAccess::SharedBorrow),
        ));
        assert!(!call_site_arguments_compatible(
            &shared_callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(other_view_ty, StructuralAccess::SharedBorrow),
            &types_with_other,
        ));
    }

    #[test]
    fn call_site_rejects_runtime_index_caller_path_and_canonical_view_scalar_read() {
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let elem_ty = test_support::ty(1);
        let canonical_view_ty = test_support::ty(2);
        let types = vec![
            primitive_decl(
                &mut names,
                elem_ty,
                semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
            ),
            element_view_decl(&mut names, canonical_view_ty, elem_ty, None),
        ];

        let mut param = test_support::parameter_at(1, elem_ty);
        param.access = StructuralAccess::SharedBorrow;
        let callee = test_support::function_with_body(
            vec![param],
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::PrimitiveScalarRead {
                        storage_scalar: semantic_vocabulary::ScalarType::Integer(
                            test_support::u32_type(),
                        ),
                        psi_operation: test_support::op(1),
                        result: AbstractResult {
                            value: test_support::val(1),
                            scalar_type: semantic_vocabulary::ScalarType::Integer(
                                test_support::u32_type(),
                            ),
                        },
                        source: test_support::place(1),
                        path: Vec::new(),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );

        let mut caller_param = test_support::parameter_at(10, canonical_view_ty);
        caller_param.access = StructuralAccess::SharedBorrow;
        let mut roots = DenseIdMap::new();
        roots.insert(
            test_support::place(10),
            StructuralWindowRoot::Parameter(caller_param),
        );

        // Negative 1: `RuntimeIndex` in caller argument path owns a caller obligation.
        let runtime_arg = StructuralArgument {
            place: test_support::place(10),
            path: vec![StructuralPathSegment::RuntimeIndex {
                index: test_support::val(9),
                obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
            }],
            access: StructuralAccess::SharedBorrow,
        };
        assert!(!call_site_arguments_compatible(
            &callee,
            &[runtime_arg],
            None,
            &roots,
            &types,
        ));

        // Negative 2: `FixedIndex` crossing canonical `ElementView { access: None }`.
        let fixed_arg = StructuralArgument {
            place: test_support::place(10),
            path: vec![StructuralPathSegment::FixedIndex(0)],
            access: StructuralAccess::SharedBorrow,
        };
        assert!(!call_site_arguments_compatible(
            &callee,
            &[fixed_arg],
            None,
            &roots,
            &types,
        ));
    }

    #[test]
    fn inline_budget_rejects_large_callee_local_frames() {
        let u32_ty = test_support::ty(1);
        let buf_ty = test_support::ty(2);
        let make_place_fact =
            |place_id: u64, ty: StructuralTypeId, byte_size: u32, escapes_address: bool| {
                abstract_operations::PlaceFact {
                    place: test_support::place(place_id),
                    structural_type: ty,
                    byte_size,
                    alignment: 8,
                    reg_class: abstract_operations::PlaceRegisterClass::Aggregate,
                    escapes_address,
                }
            };
        let make_callee = |params: Vec<StructuralParameterDeclaration>,
                           place_facts: Vec<abstract_operations::PlaceFact>,
                           is_simd: bool| {
            let mut ops = Vec::new();
            if is_simd {
                ops.push(AbstractOperation::IntegerBitOp {
                    psi_operation: test_support::op(1),
                    result: test_support::val(2),
                    scalar_type: test_support::u32_type(),
                    operation: semantic_vocabulary::ScalarBitOperation::CountOnes,
                    operand: test_support::val(1),
                });
            }
            ops.push(AbstractOperation::ReturnUnit {
                psi_edge: test_support::edge(1),
                cleanup_actions: Vec::new(),
            });
            let mut function =
                test_support::function_with_body(params, vec![test_support::entry(1, ops)]);
            function.place_facts = place_facts;
            function
        };

        // Negative: tiny 1-block cold fallback with a 64 KiB local buffer must NOT inline
        // under either `FullAcyclic` or `SimdLeavesOnly`.
        let fallback_64k = make_callee(
            Vec::new(),
            vec![make_place_fact(1, buf_ty, 65_536, false)],
            true,
        );
        let mut facts = CalleeInlineFacts::default();
        assert!(!facts.within_budget(&fallback_64k, 1, InlineMode::FullAcyclic, 4, 0));
        assert!(!facts.within_budget(&fallback_64k, 1, InlineMode::SimdLeavesOnly, 4, 0));
        assert_eq!(facts.local_frame_bytes(&fallback_64k), 65_536);

        // Boundary: 4096 B passes, 4097 B fails.
        let at_limit = make_callee(
            Vec::new(),
            vec![make_place_fact(1, buf_ty, 4_096, false)],
            false,
        );
        assert!(CalleeInlineFacts::default().within_budget(
            &at_limit,
            1,
            InlineMode::FullAcyclic,
            4,
            0
        ));
        let over_limit = make_callee(
            Vec::new(),
            vec![make_place_fact(1, buf_ty, 4_097, false)],
            false,
        );
        assert!(!CalleeInlineFacts::default().within_budget(
            &over_limit,
            1,
            InlineMode::FullAcyclic,
            4,
            0
        ));

        // Positive: a 64 KiB borrowed parameter does NOT count as callee local frame growth.
        let mut borrowed_param = test_support::parameter_at(10, buf_ty);
        borrowed_param.access = StructuralAccess::SharedBorrow;
        let borrows_large = make_callee(
            vec![borrowed_param],
            vec![
                make_place_fact(10, buf_ty, 65_536, true),
                make_place_fact(11, u32_ty, 64, false),
            ],
            false,
        );
        let mut borrow_facts = CalleeInlineFacts::default();
        assert_eq!(borrow_facts.local_frame_bytes(&borrows_large), 64);
        assert!(borrow_facts.within_budget(&borrows_large, 1, InlineMode::FullAcyclic, 4, 0));
    }

    #[test]
    fn call_site_rejects_linear_local_substituted_into_mutable_block_parameter_binding() {
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let u32_ty = test_support::ty(1);
        let record_ty = test_support::ty(2);
        let types = vec![
            primitive_decl(
                &mut names,
                u32_ty,
                semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
            ),
            StructuralTypeDeclaration {
                id: record_ty,
                declaration_identity: Default::default(),
                identity: names.intern("Buffer"),
                shape: StructuralTypeShape::FixedArray {
                    element: u32_ty,
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];

        let mut param = test_support::parameter_at(1, record_ty);
        param.access = StructuralAccess::MutableBorrow;
        let mut loop_param = test_support::parameter_at(2, record_ty);
        loop_param.access = StructuralAccess::MutableBorrow;
        let callee = test_support::function_with_body(
            vec![param],
            vec![
                test_support::entry(
                    1,
                    vec![AbstractOperation::Jump {
                        psi_edge: test_support::edge(1),
                        target: test_support::block_id(2),
                        bindings: Vec::new(),
                        structural_bindings: vec![AbstractStructuralBinding {
                            parameter: loop_param.place,
                            argument: StructuralArgument {
                                place: test_support::place(1),
                                path: Vec::new(),
                                access: StructuralAccess::MutableBorrow,
                            },
                        }],
                        cleanup_actions: Vec::new(),
                    }],
                ),
                AbstractBlock {
                    block: test_support::block_id(2),
                    structural_parameters: vec![loop_param],
                    parameters: Vec::new(),
                    operations: vec![AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(2),
                        cleanup_actions: Vec::new(),
                    }],
                },
            ],
        );

        let arg = StructuralArgument {
            place: test_support::place(50),
            path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
        };
        let make_roots = |multiplicity: terminal_psi::StructuralMultiplicity| {
            let mut roots = DenseIdMap::new();
            roots.insert(
                arg.place,
                StructuralWindowRoot::OwnedResult {
                    producer: test_support::op(55),
                    result: StructuralOperationResult {
                        place: arg.place,
                        structural_type: record_ty,
                        multiplicity,
                        claims: Vec::new(),
                        qualifications: Vec::new(),
                        qualification_establishments: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                    },
                },
            );
            roots
        };

        assert!(!call_site_arguments_compatible(
            &callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(terminal_psi::StructuralMultiplicity::Linear),
            &types,
        ));
        assert!(call_site_arguments_compatible(
            &callee,
            std::slice::from_ref(&arg),
            None,
            &make_roots(terminal_psi::StructuralMultiplicity::Unrestricted),
            &types,
        ));
    }
}
