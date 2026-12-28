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
    InlinedValueOrigin, StructuralCopyPath, StructuralWindowRoot, ValueBinding,
    compute_function_place_facts,
};
use calling_conventions::terminal_layout::StructuralLayoutResolver;
use language_core::sealed_intrinsics::CoreResidentOperation;
use optimization_core::{Optimization, OptimizationSelections};
use optimization_unit::PsiOptimizationUnit;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CanonicalStructuralPathSegment, EdgeId, MachineId, ObligationId,
    OperationId, PlaceId, ScalarType, StructuralTypeId, ValueId,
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
// A guarded accessor can include a length check, an indexed projection
// and a fallback return after its own wrappers have been inlined.
const ACCESSOR_MAX_OPS: usize = 32;
const ACCESSOR_MAX_BLOCKS: usize = 8;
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
// Repeated sites duplicate local storage. Charge the actual layout of each
// new indexed-borrow copy here too, even if selection can later alias it.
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

    fn local_frame_bytes(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayoutResolver<'_>,
    ) -> u64 {
        *self
            .local_frame_bytes
            .get_or_insert_with(|| callee_local_frame_bytes(callee, layouts))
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

    fn local_bytes(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayoutResolver<'_>,
    ) -> u64 {
        *self
            .local_bytes
            .get_or_insert_with(|| callee_non_vector_local_bytes(callee, layouts))
    }

    fn within_budget(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayoutResolver<'_>,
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
        if self.local_frame_bytes(callee, layouts) > MAX_INLINED_CALLEE_FRAME_BYTES {
            return false;
        }
        let local_bytes = self.local_bytes(callee, layouts);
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
                    // The dispatcher may already be large. Keep the same absolute
                    // caller ceiling and admit only scalar reads without local storage.
                    return ops <= ACCESSOR_MAX_OPS
                        && blocks <= ACCESSOR_MAX_BLOCKS
                        && self.local_frame_bytes(callee, layouts) == 0
                        && !self.has_cfg_loop(callee)
                        && is_read_accessor(callee);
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
        slice_borrows: &DenseIdMap<BoundaryMachineId, StructuralAccess>,
        structural_types: &[StructuralTypeDeclaration],
    ) -> bool {
        *self.sound.get_or_insert_with(|| {
            !excluded_machines.contains_key(&callee.machine)
                && callee_is_sound_to_inline(
                    callee,
                    Some(lowering_facts),
                    slice_borrows,
                    structural_types,
                )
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
    // Register classification can leave aggregate sizes unset. Resolve storage
    // from the plan once, including authored layouts, padding and array strides.
    let layouts = (mode != InlineMode::Off && plan.functions.len() >= 2).then(|| {
        StructuralLayoutResolver::with_storage_inputs(
            plan.structural_types.iter(),
            plan.structural_types.storage_inputs(),
        )
    });
    let Some(Ok(layouts)) = layouts else {
        if take_blocks {
            optimization_unit::refresh_functions_after_abstract_inlining_taking(unit, plan, &[])?;
        }
        return Ok(Vec::new());
    };

    // Only the two sealed resident projections are pure descriptor formation.
    // Keep their boundary identity for settlement during target lowering.
    let mut slice_borrows = DenseIdMap::new();
    for boundary in &plan.boundary_machines {
        if let Some(access) = boundary
            .declaration
            .as_ref()
            .and_then(|declaration| compatibility::resident_slice_access(declaration.execution))
        {
            slice_borrows.insert(boundary.id, access);
        }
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
    // Build direct call graph in a flat CSR table and record per-callee call-site counts.
    let mut call_site_counts: Vec<usize> = vec![0; machine_count];
    let mut edge_builder = arena::CsrBuilder::new(machine_count as u32);
    let mut edge_pairs: Vec<(u32, usize)> = Vec::new();
    let mut caller_edges: Vec<usize> = Vec::new();
    for (caller_idx, function) in plan.functions.iter().enumerate() {
        caller_edges.clear();
        for block in &function.blocks {
            for operation in &block.operations {
                if let Some(callee_machine) = direct_callee_machine(operation)
                    && let Some(&callee_idx) = machine_index.get(&callee_machine)
                {
                    caller_edges.push(callee_idx);
                    call_site_counts[callee_idx] += 1;
                }
            }
        }
        if caller_edges.len() > 1 {
            if !caller_edges.is_sorted() {
                caller_edges.sort_unstable();
            }
            caller_edges.dedup();
        }
        let caller_row = caller_idx as u32;
        for &callee_idx in &caller_edges {
            edge_builder
                .count(caller_row)
                .expect("call graph caller row within machine count");
            edge_pairs.push((caller_row, callee_idx));
        }
    }
    let mut edge_fill = edge_builder
        .start_fill::<usize>()
        .expect("call graph edge count fits in u32");
    for (caller_row, callee_idx) in edge_pairs {
        edge_fill
            .push(caller_row, callee_idx)
            .expect("call graph edge scatter matches count pass");
    }
    let edges = edge_fill
        .finish()
        .expect("call graph CSR scatter fills every counted edge");
    // Tarjan SCC: emits components in reverse topological order (callees before callers!).
    let (sccs, is_cyclic) = tarjan_sccs(machine_count, &edges);
    let mut scc_of = vec![0usize; machine_count];
    for (scc_index, component) in sccs.iter().enumerate() {
        for &member in component {
            scc_of[member] = scc_index;
        }
    }
    let mut scc_height = vec![0usize; sccs.len()];
    for (scc_index, component) in sccs.iter().enumerate() {
        let mut max_child_height: Option<usize> = None;
        for &member in component {
            for &callee_idx in edges.row(member as u32) {
                let callee_scc = scc_of[callee_idx];
                if callee_scc != scc_index {
                    max_child_height =
                        Some(max_child_height.map_or(scc_height[callee_scc], |height| {
                            height.max(scc_height[callee_scc])
                        }));
                }
            }
        }
        scc_height[scc_index] = max_child_height.map_or(0, |height| height + 1);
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
        let has_eligible_callee = edges.row(caller_idx as u32).iter().any(|&callee_idx| {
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
        let mut caller_local_bytes = callee_non_vector_local_bytes(caller, &layouts);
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
                InlineSearchContext {
                    read_slots,
                    caller_idx,
                    machine_index: &machine_index,
                    is_cyclic: &is_cyclic,
                    call_site_counts: &call_site_counts,
                    callee_facts: read_facts,
                    excluded_machines: &excluded_machines,
                    lowering_facts,
                    slice_borrows: &slice_borrows,
                    structural_types,
                    layouts: &layouts,
                    mode,
                },
                CallerScanState {
                    caller_ops,
                    caller_local_bytes,
                    start_block: cursor_block,
                    start_op: cursor_op,
                },
                &mut caller_roots,
            );
            let Some(site) = next_site else {
                break;
            };
            let Some(callee_ref) = read_slots[site.callee_index].as_ref() else {
                break;
            };
            let allocator = id_allocator.get_or_insert_with(|| IdAllocator::from_function(caller));
            let roots_ref = caller_roots
                .as_mut()
                .expect("caller roots initialized before inline_call_site");
            if let Some(op_delta) = inline_call_site(
                caller,
                &site,
                callee_ref,
                roots_ref,
                structural_types,
                allocator,
            ) {
                changed = true;
                cursor_block = site.block_index;
                cursor_op = site.operation_index;
                caller_ops = (caller_ops as isize + op_delta).max(0) as usize;
                caller_local_bytes = caller_local_bytes.saturating_add(site.local_bytes);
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
        // Reclassification can make an existing vector place memory-backed.
        // Also retain the aligned costs of copies introduced at inline sites.
        let local_bytes = caller_local_bytes.max(callee_non_vector_local_bytes(caller, &layouts));
        let sound = !excluded_machines.contains_key(&caller.machine)
            && callee_is_sound_to_inline(
                caller,
                Some(lowering_facts),
                &slice_borrows,
                structural_types,
            );
        let frame_bytes = callee_local_frame_bytes(caller, &layouts);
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
            for &callee_idx in edges.row(caller_idx as u32) {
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
                    let frame_bytes = facts.local_frame_bytes(callee, &layouts);
                    if frame_bytes <= MAX_INLINED_CALLEE_FRAME_BYTES {
                        facts.is_simd_or_bitop(callee);
                        facts.has_cfg_loop(callee);
                        facts.local_bytes(callee, &layouts);
                        facts.is_sound(
                            callee,
                            lowering_facts,
                            &excluded_machines,
                            &slice_borrows,
                            structural_types,
                        );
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
    let keep = compute_reachable_machines(plan, lowering_facts, &excluded_machines);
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
    if let Some(keep) = keep
        && keep.iter().any(|&flag| !flag)
    {
        let mut pruned_machines = Vec::new();
        for (index, function) in plan.functions.iter().enumerate() {
            if !keep[index] {
                pruned_machines.push(function.machine);
            }
        }
        optimization_unit::prune_unreachable_functions_after_abstract_inlining(unit, plan, &keep);
        if !pruned_machines.is_empty() {
            pruned_machines.sort_unstable();
            modified_machines.retain(|machine| pruned_machines.binary_search(machine).is_err());
        }
    }
    Ok(modified_machines)
}

fn compute_reachable_machines(
    plan: &AbstractOperationPlan,
    lowering_facts: &AdmittedLoweringFacts,
    excluded_machines: &DenseIdMap<MachineId, ()>,
) -> Option<Vec<bool>> {
    if plan.functions.len() <= 1 {
        return None;
    }
    let mut roots = Vec::new();
    roots.push(plan.entry);
    roots.extend_from_slice(lowering_facts.additional_exports());
    for entry in lowering_facts.installed_interrupts().entries() {
        roots.push(entry.machine);
        roots.push(entry.entry().shared_contract().machine);
    }
    for helper in lowering_facts.installed_interrupts().helpers() {
        roots.push(helper.machine());
        roots.push(helper.installation_machine());
    }
    for callback in lowering_facts.native_callbacks().callbacks() {
        roots.push(callback.registrar_machine);
        roots.push(callback.entry().shared_contract().machine);
    }
    for body in lowering_facts.checked_bodies() {
        roots.push(body.machine);
    }
    for root in lowering_facts.private_entry_roots() {
        roots.push(root.caller);
        roots.extend_from_slice(&root.entries);
    }
    for function in &plan.functions {
        if excluded_machines.contains_key(&function.machine)
            || lowering_facts
                .assembly_hardware_entry(function.machine)
                .is_some()
            || lowering_facts
                .assembly_call_plan(function.machine)
                .is_some()
        {
            roots.push(function.machine);
        }
    }
    compute_reachable_from_roots(
        &plan.functions,
        &plan.callables,
        &plan.provider_candidates,
        &roots,
    )
}

fn compute_reachable_from_roots(
    functions: &[AbstractFunction],
    callables: &terminal_psi::TerminalCallableCatalog,
    provider_candidates: &[terminal_psi::ProviderCandidateConformance],
    roots: &[MachineId],
) -> Option<Vec<bool>> {
    let function_count = functions.len();
    if function_count <= 1 {
        return None;
    }
    let mut index_by_machine: DenseIdMap<MachineId, usize> = DenseIdMap::new();
    for (index, function) in functions.iter().enumerate() {
        index_by_machine.insert(function.machine, index);
    }
    let mut providers_by_boundary: DenseIdMap<BoundaryMachineId, Vec<MachineId>> =
        DenseIdMap::new();
    for candidate in provider_candidates {
        if let Some(list) = providers_by_boundary.get_mut(&candidate.boundary) {
            list.push(candidate.candidate);
        } else {
            providers_by_boundary.insert(candidate.boundary, vec![candidate.candidate]);
        }
    }
    let mut reachable = vec![false; function_count];
    let mut worklist = Vec::new();
    for &machine in roots {
        if let Some(&index) = index_by_machine.get(&machine)
            && !reachable[index]
        {
            reachable[index] = true;
            worklist.push(index);
        }
    }
    let mut references = Vec::new();
    while let Some(function_index) = worklist.pop() {
        for block in &functions[function_index].blocks {
            for operation in &block.operations {
                references.clear();
                if !collect_referenced_machines(
                    operation,
                    callables,
                    &providers_by_boundary,
                    &mut references,
                ) {
                    return None;
                }
                for &callee in &references {
                    if let Some(&index) = index_by_machine.get(&callee)
                        && !reachable[index]
                    {
                        reachable[index] = true;
                        worklist.push(index);
                    }
                }
            }
        }
    }
    Some(reachable)
}

/// Exhaustively collect every machine referenced by an `AbstractOperation`.
/// Returns `false` if a `SelectMachine` descriptor is missing so pruning fails closed.
fn collect_referenced_machines(
    operation: &AbstractOperation,
    callables: &terminal_psi::TerminalCallableCatalog,
    providers_by_boundary: &DenseIdMap<BoundaryMachineId, Vec<MachineId>>,
    out: &mut Vec<MachineId>,
) -> bool {
    // Owned cleanup is a call on the outgoing edge. Its machine must
    // survive pruning even when it has no ordinary call sites.
    for (_, actions) in operation.cleanup_rosters() {
        out.extend(
            actions
                .iter()
                .filter_map(TerminalAffineCleanupAction::invoked_machine),
        );
    }
    match operation {
        AbstractOperation::Call { callee, .. } => out.push(*callee),
        AbstractOperation::CallStructural {
            callee: AbstractCallTarget::Machine(callee),
            ..
        } => out.push(*callee),
        AbstractOperation::InvokeNoNormal { callee, .. } => out.push(*callee),
        AbstractOperation::MachineAddress { machine, .. }
        | AbstractOperation::EstablishNativeCodeLayout { machine, .. } => out.push(*machine),
        AbstractOperation::SelectMachine { descriptor, .. } => {
            let Some(selected) = callables.descriptor(*descriptor) else {
                return false;
            };
            out.push(selected.machine);
        }
        AbstractOperation::BoundaryCall { boundary, .. }
        | AbstractOperation::ExternalCompletion { boundary, .. } => {
            if let Some(candidates) = providers_by_boundary.get(boundary) {
                out.extend_from_slice(candidates);
            }
        }
        AbstractOperation::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
            ..
        } => out.push(*target),
        AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::CallStructural {
            callee: AbstractCallTarget::Callable { .. },
            ..
        }
        | AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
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
        | AbstractOperation::PortWrite { .. }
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
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => {}
    }
    true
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

fn tarjan_sccs(node_count: usize, edges: &arena::CsrTable<usize>) -> (Vec<Vec<usize>>, Vec<bool>) {
    let mut next_index = 0u32;
    let mut indices: Vec<Option<u32>> = vec![None; node_count];
    let mut lowlinks: Vec<u32> = vec![0; node_count];
    let mut on_stack: Vec<bool> = vec![false; node_count];
    let mut stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut frames: Vec<(usize, usize)> = Vec::new();

    for start in 0..node_count {
        if indices[start].is_some() {
            continue;
        }
        let index = next_index;
        next_index += 1;
        indices[start] = Some(index);
        lowlinks[start] = index;
        stack.push(start);
        on_stack[start] = true;
        frames.push((start, 0));

        while let Some((node, edge_cursor)) = frames.last_mut() {
            let node = *node;
            let neighbors = edges.row(node as u32);
            if *edge_cursor < neighbors.len() {
                let neighbor = neighbors[*edge_cursor];
                *edge_cursor += 1;
                if indices[neighbor].is_none() {
                    let neighbor_index = next_index;
                    next_index += 1;
                    indices[neighbor] = Some(neighbor_index);
                    lowlinks[neighbor] = neighbor_index;
                    stack.push(neighbor);
                    on_stack[neighbor] = true;
                    frames.push((neighbor, 0));
                } else if on_stack[neighbor] {
                    let neighbor_index = indices[neighbor].unwrap();
                    lowlinks[node] = lowlinks[node].min(neighbor_index);
                }
            } else {
                let node_index = indices[node].unwrap();
                if lowlinks[node] == node_index {
                    let mut component = Vec::new();
                    while let Some(member) = stack.pop() {
                        on_stack[member] = false;
                        component.push(member);
                        if member == node {
                            break;
                        }
                    }
                    sccs.push(component);
                }
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    lowlinks[parent] = lowlinks[parent].min(lowlinks[node]);
                }
            }
        }
    }

    let mut is_cyclic = vec![false; node_count];
    for component in &sccs {
        if component.len() > 1 {
            for &member in component {
                is_cyclic[member] = true;
            }
        } else if let &[single] = component.as_slice()
            && edges.row(single as u32).contains(&single)
        {
            is_cyclic[single] = true;
        }
    }
    (sccs, is_cyclic)
}

fn callee_non_vector_local_bytes(
    function: &AbstractFunction,
    layouts: &StructuralLayoutResolver<'_>,
) -> u64 {
    let mut total = 0u64;
    for block in &function.blocks {
        for operation in &block.operations {
            let (AbstractOperation::EstablishStructuralLocal { result, .. }
            | AbstractOperation::EstablishZeroedStructural { result, .. }
            | AbstractOperation::EstablishScalarArray { result, .. }
            | AbstractOperation::EstablishStructuralArray { result, .. }) = operation
            else {
                continue;
            };
            let Ok(slot_index) = function
                .place_facts
                .binary_search_by_key(&result.place, |fact| fact.place)
            else {
                return u64::MAX;
            };
            if function.place_facts[slot_index].reg_class.is_vector() {
                continue;
            }
            let Ok(shape) = layouts.shape(result.structural_type) else {
                return u64::MAX;
            };
            if shape.byte_size > 32 {
                total = total.saturating_add(u64::from(shape.byte_size));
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

fn callee_local_frame_bytes(
    function: &AbstractFunction,
    layouts: &StructuralLayoutResolver<'_>,
) -> u64 {
    let mut total: u64 = 0;
    for type_id in callee_local_types(function) {
        let Ok(shape) = layouts.shape(type_id) else {
            return u64::MAX;
        };
        total = total.saturating_add(u64::from(shape.byte_size));
    }
    total
}

fn callee_local_types(function: &AbstractFunction) -> impl Iterator<Item = StructuralTypeId> + '_ {
    function.place_facts.iter().filter_map(|fact| {
        let is_parameter = function
            .structural_parameters
            .iter()
            .any(|parameter| parameter.place == fact.place);
        (!is_parameter).then_some(fact.structural_type)
    })
}

fn is_read_accessor(function: &AbstractFunction) -> bool {
    if !matches!(function.result, AbstractFunctionResult::Scalar(_)) {
        return false;
    }
    let mut reads_storage = false;
    for operation in function.blocks.iter().flat_map(|block| &block.operations) {
        if matches!(
            operation,
            AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        ) {
            reads_storage = true;
        } else if !matches!(
            operation,
            AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Return { .. }
        ) {
            return false;
        }
    }
    reads_storage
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
    for (block_index, block) in function.blocks.iter().enumerate() {
        index_by_id.insert(block.block, block_index);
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
        let successors: Vec<usize> = targets
            .iter()
            .filter_map(|id| index_by_id.get(id).copied())
            .collect();
        state[start] = 1;
        stack.push((start, successors, 0));
        while let Some((node, successors, cursor)) = stack.last_mut() {
            if *cursor < successors.len() {
                let next = successors[*cursor];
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

struct IdAllocator {
    next_block: u64,
    next_value: u64,
    next_place: u64,
    next_op: u64,
    next_edge: u64,
    next_obligation: u64,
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
    caller_obligation_origins: &'a [(ObligationId, (MachineId, OperationId, ObligationId))],
    current_op: Cell<Option<OperationId>>,
    next_obligation: Cell<u64>,
    emitted_obligation_origins: RefCell<Vec<InlinedObligationOrigin>>,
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

mod compatibility;
mod inline_site;
mod remapper;
#[cfg(test)]
mod tests;

use compatibility::{
    CallerScanState, InlineSearchContext, InlineSite, callee_is_sound_to_inline,
    find_next_inline_site, operation_structural_result, try_convert_path_to_canonical,
};
use inline_site::{
    fold_impossible_cpu_feature_probes, inline_call_site, merge_trivial_jump_blocks,
};
