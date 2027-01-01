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
    InlinedValueOrigin, StructuralCopyPath, StructuralScalarStoreDestination, ValueBinding,
    compute_function_place_facts,
};
use calling_conventions::terminal_layout::StructuralLayouts;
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
const HOT_LOOP_CALLEE_MAX_OPS: usize = 220;
const HOT_LOOP_CALLEE_MAX_BLOCKS: usize = 32;
const GENERAL_CALLEE_MAX_OPS: usize = 180;
const GENERAL_CALLEE_MAX_BLOCKS: usize = 32;
const HOT_SITE_CALLEE_MAX_OPS: usize = 280;
const HOT_SITE_CALLEE_MAX_BLOCKS: usize = 48;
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CallSiteHotness {
    Cold,
    Warm,
    Hot,
}

pub(super) struct CompletedInline {
    pub(super) function: AbstractFunction,
    pub(super) facts: CalleeInlineFacts,
    changed: bool,
    became_verbatim: bool,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct CalleeInlineFacts {
    op_count: Option<usize>,
    local_frame_bytes: Option<u64>,
    is_simd_or_bitop: Option<bool>,
    has_cfg_loop: Option<bool>,
    local_bytes: Option<u64>,
    sound: Option<bool>,
    has_cpu_feature_probe: Option<bool>,
    has_window_store_ops: Option<bool>,
    has_boundary_call: Option<bool>,
}

/// Dense `u64` identifier wrapper using a 1-instruction Fibonacci multiply-shift
/// mix instead of 8-byte serial FNV-1a inside hot `DirectProbeTable` lookups.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct FastId(u64);

impl arena::FnvKey for FastId {
    #[inline(always)]
    fn fnv1a_hash(self) -> u64 {
        let mixed = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    }
}

/// Non-`Copy` value map with O(1) epoch reset (`DirectProbeTable::clear` avoids
/// high-watermark `buckets.fill(0)` memsets across thousands of small sites).
struct EpochValueMap<V> {
    index: arena::DirectProbeTable<FastId, arena::Handle<Option<V>>>,
    values: arena::Arena<Option<V>>,
}

impl<V> Default for EpochValueMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> EpochValueMap<V> {
    #[inline]
    fn new() -> Self {
        Self {
            index: arena::DirectProbeTable::new(),
            values: arena::Arena::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[inline]
    fn len(&self) -> usize {
        self.values.len()
    }

    #[inline]
    fn clear(&mut self) {
        self.index.clear();
        self.values.reset_retain_capacity();
    }

    #[inline]
    fn contains_key(&self, key: u64) -> bool {
        self.index.contains_key(FastId(key))
    }

    #[inline]
    fn get(&self, key: u64) -> Option<&V> {
        let handle = self.index.get(FastId(key))?;
        self.values.try_get(handle)?.as_ref()
    }

    #[inline]
    fn insert(&mut self, key: u64, value: V) {
        if let Some(handle) = self.index.get(FastId(key)) {
            *self.values.get_mut(handle) = Some(value);
        } else {
            let handle = self.values.insert(Some(value));
            self.index.insert(FastId(key), handle);
        }
    }

    #[cfg(test)]
    fn values_iter(&self) -> impl Iterator<Item = &V> {
        self.values
            .storage_slice()
            .iter()
            .filter_map(Option::as_ref)
    }
}

/// Batched single-block scalar substitution map with O(1) epoch reset and
/// `[min_key, max_key]` fast-path rejection for untouched caller operands.
struct PendingValueSubsts {
    table: arena::DirectProbeTable<FastId, u64>,
    min_key: u64,
    max_key: u64,
}

impl Default for PendingValueSubsts {
    fn default() -> Self {
        Self {
            table: arena::DirectProbeTable::new(),
            min_key: u64::MAX,
            max_key: 0,
        }
    }
}

impl PendingValueSubsts {
    #[inline]
    fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        self.table.clear();
        self.min_key = u64::MAX;
        self.max_key = 0;
    }

    #[inline]
    fn insert(&mut self, old_raw: u64, new_raw: u64) {
        self.table.insert(FastId(old_raw), new_raw);
        if old_raw < self.min_key {
            self.min_key = old_raw;
        }
        if old_raw > self.max_key {
            self.max_key = old_raw;
        }
    }

    #[inline]
    fn resolve(&self, value: ValueId) -> ValueId {
        let mut current = value.get();
        if current < self.min_key || current > self.max_key {
            return value;
        }
        let Some(mut next) = self.table.get(FastId(current)) else {
            return value;
        };
        while next != current {
            current = next;
            if current < self.min_key || current > self.max_key {
                break;
            }
            let Some(following) = self.table.get(FastId(current)) else {
                break;
            };
            next = following;
        }
        ValueId::new(current).expect("resolved pending value id must be nonzero")
    }
}

/// Worker-local recycled scratch tables reused across callers and inlined call
/// sites, eliminating per-site `DenseIdMap` allocations, sparse-ID span blowups,
/// and high-watermark bucket clears.
#[derive(Default)]
struct InlineScratch {
    value_map: arena::DirectProbeTable<FastId, u64>,
    op_map: arena::DirectProbeTable<FastId, u64>,
    edge_map: arena::DirectProbeTable<FastId, u64>,
    block_map: arena::DirectProbeTable<FastId, u64>,
    place_map: EpochValueMap<PlaceSubst>,
    new_window_roots: EpochValueMap<StructuralScalarStoreDestination>,
    caller_roots: EpochValueMap<StructuralScalarStoreDestination>,
    caller_roots_ready: bool,
    pending_value_substs: PendingValueSubsts,
    pending_producer_substs: EpochValueMap<StructuralScalarStoreDestination>,
    boundary_pinned_values: arena::DirectProbeTable<FastId, u8>,
    boundary_pinned_ready: bool,
    block_pos: arena::DirectProbeTable<FastId, u32>,
    const_bools: arena::DirectProbeTable<FastId, u8>,
    param_arg_by_place: arena::DirectProbeTable<FastId, u32>,
}

impl InlineScratch {
    #[inline]
    fn reset_for_caller(&mut self) {
        self.caller_roots.clear();
        self.caller_roots_ready = false;
        self.pending_value_substs.clear();
        self.pending_producer_substs.clear();
        self.boundary_pinned_values.clear();
        self.boundary_pinned_ready = false;
    }

    #[inline]
    fn reset_for_site(&mut self) {
        self.value_map.clear();
        self.op_map.clear();
        self.edge_map.clear();
        self.block_map.clear();
        self.place_map.clear();
        self.new_window_roots.clear();
    }
}

#[inline]
fn resolve_pending_value(pending: &PendingValueSubsts, value: ValueId) -> ValueId {
    pending.resolve(value)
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
        layouts: &StructuralLayouts<'_>,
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
            .get_or_insert_with(|| function_has_cfg_loop(callee, None))
    }

    fn local_bytes(&mut self, callee: &AbstractFunction, layouts: &StructuralLayouts<'_>) -> u64 {
        *self
            .local_bytes
            .get_or_insert_with(|| callee_non_vector_local_bytes(callee, layouts))
    }

    pub(super) fn has_cpu_feature_probe(&self, callee: &AbstractFunction) -> bool {
        self.has_cpu_feature_probe
            .unwrap_or_else(|| callee_has_cpu_feature_probe(callee))
    }

    pub(super) fn has_window_store_ops(&self, callee: &AbstractFunction) -> bool {
        self.has_window_store_ops
            .unwrap_or_else(|| callee_has_window_store_ops(callee))
    }

    pub(super) fn has_boundary_call(&self, callee: &AbstractFunction) -> bool {
        self.has_boundary_call
            .unwrap_or_else(|| callee_has_boundary_call(callee))
    }

    /// Populate all single-pass body scan booleans (`is_simd_or_bitop`,
    /// `local_bytes`, `has_cpu_feature_probe`, `has_window_store_ops`,
    /// `has_boundary_call`) in one combined pass over `callee`.
    fn populate_body_scan(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayouts<'_>,
        min_local_bytes: u64,
    ) {
        let (is_simd, scanned_local_bytes, has_probe, has_window_store, has_boundary) =
            scan_callee_body_facts(callee, layouts);
        self.is_simd_or_bitop = Some(is_simd);
        self.local_bytes = Some(min_local_bytes.max(scanned_local_bytes));
        self.has_cpu_feature_probe = Some(has_probe);
        self.has_window_store_ops = Some(has_window_store);
        self.has_boundary_call = Some(has_boundary);
    }

    /// Returns `Some(decision)` whenever `within_budget_at_hotness` produces the
    /// same boolean for all of `{Cold, Warm, Hot}`, avoiding CFG hotness analysis
    /// on tiny wrappers, SIMD leaves, and clearly over-budget callees.
    #[allow(clippy::too_many_arguments)]
    fn within_budget_without_hotness(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayouts<'_>,
        call_sites: usize,
        mode: InlineMode,
        caller_ops: usize,
        caller_local_bytes: u64,
    ) -> Option<bool> {
        let ops = self.op_count(callee);
        let blocks = callee.blocks.len();
        if caller_ops + ops > SMALL_LEAF_CALLER_MAX_OPS {
            return Some(false);
        }
        if mode == InlineMode::Off {
            return Some(false);
        }
        if self.local_frame_bytes(callee, layouts) > MAX_INLINED_CALLEE_FRAME_BYTES {
            return Some(false);
        }
        let local_bytes = self.local_bytes(callee, layouts);
        let max_local_bytes = if call_sites <= 1 {
            MAX_INLINED_CALLEE_LOCAL_BYTES
        } else {
            MAX_REPEATED_INLINE_LOCAL_BYTES
        };
        if local_bytes > max_local_bytes {
            return Some(false);
        }
        if local_bytes > 0
            && caller_local_bytes.saturating_add(local_bytes) > MAX_CALLER_LOCAL_BYTES
        {
            return Some(false);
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
            InlineMode::Off => Some(false),
            InlineMode::SimdLeavesOnly => Some(is_small_simd_leaf),
            InlineMode::FullAcyclic => {
                if is_small_simd_leaf || is_tiny_wrapper {
                    return Some(true);
                }
                if caller_ops + ops > CALLER_MAX_OPS {
                    let accessor_ok = ops <= ACCESSOR_MAX_OPS
                        && blocks <= ACCESSOR_MAX_BLOCKS
                        && self.local_frame_bytes(callee, layouts) == 0
                        && !self.has_cfg_loop(callee)
                        && is_read_accessor(callee);
                    return (!accessor_ok).then_some(false);
                }
                if self.has_cfg_loop(callee) {
                    if ops > HOT_LOOP_CALLEE_MAX_OPS
                        || blocks > HOT_LOOP_CALLEE_MAX_BLOCKS
                        || local_bytes > 256
                    {
                        return Some(false);
                    }
                    return None;
                }
                if call_sites <= 1 {
                    if ops > SINGLE_SITE_CALLEE_MAX_OPS || blocks > SINGLE_SITE_CALLEE_MAX_BLOCKS {
                        return Some(false);
                    }
                    return None;
                }
                if ops > HOT_SITE_CALLEE_MAX_OPS || blocks > HOT_SITE_CALLEE_MAX_BLOCKS {
                    return Some(false);
                }
                None
            }
        }
    }

    #[cfg(test)]
    fn within_budget(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayouts<'_>,
        call_sites: usize,
        mode: InlineMode,
        caller_ops: usize,
        caller_local_bytes: u64,
    ) -> bool {
        self.within_budget_at_hotness(
            callee,
            layouts,
            call_sites,
            mode,
            CallSiteHotness::Warm,
            caller_ops,
            caller_local_bytes,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn within_budget_at_hotness(
        &mut self,
        callee: &AbstractFunction,
        layouts: &StructuralLayouts<'_>,
        call_sites: usize,
        mode: InlineMode,
        site_hotness: CallSiteHotness,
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
                if site_hotness == CallSiteHotness::Cold {
                    return false;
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
                    let (max_ops, max_blocks) = match site_hotness {
                        CallSiteHotness::Hot => {
                            (HOT_LOOP_CALLEE_MAX_OPS, HOT_LOOP_CALLEE_MAX_BLOCKS)
                        }
                        CallSiteHotness::Warm | CallSiteHotness::Cold => {
                            (LOOP_CALLEE_MAX_OPS, LOOP_CALLEE_MAX_BLOCKS)
                        }
                    };
                    return ops <= max_ops && blocks <= max_blocks && local_bytes <= 256;
                }
                if call_sites <= 1
                    && ops <= SINGLE_SITE_CALLEE_MAX_OPS
                    && blocks <= SINGLE_SITE_CALLEE_MAX_BLOCKS
                {
                    return true;
                }
                let (max_ops, max_blocks) = match site_hotness {
                    CallSiteHotness::Hot => (HOT_SITE_CALLEE_MAX_OPS, HOT_SITE_CALLEE_MAX_BLOCKS),
                    CallSiteHotness::Warm | CallSiteHotness::Cold => {
                        (GENERAL_CALLEE_MAX_OPS, GENERAL_CALLEE_MAX_BLOCKS)
                    }
                };
                ops <= max_ops && blocks <= max_blocks
            }
        }
    }

    fn is_sound(
        &mut self,
        callee: &AbstractFunction,
        lowering_facts: &AdmittedLoweringFacts,
        excluded_machines: &DenseIdMap<MachineId, ()>,
        slice_borrows: &DenseIdMap<BoundaryMachineId, StructuralAccess>,
        type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    ) -> bool {
        *self.sound.get_or_insert_with(|| {
            !excluded_machines.contains_key(&callee.machine)
                && callee_is_sound_to_inline(
                    callee,
                    Some(lowering_facts),
                    slice_borrows,
                    type_index,
                )
        })
    }
}

/// Fold target-impossible probes before counting calls. Each range owns
/// consecutive callers, so the merge preserves caller and callee order.
fn prepare_inlining_graph<Workers: optimization_core::function_ranges::FunctionRanges>(
    functions: &mut [AbstractFunction],
    machine_index: &DenseIdMap<MachineId, usize>,
    target: target::NativeTarget,
    structural_types: &[StructuralTypeDeclaration],
    can_fold: impl Fn(MachineId) -> bool + Sync,
) -> (Vec<MachineId>, Vec<usize>, arena::CsrTable<usize>) {
    let machine_count = functions.len();
    let ranges = optimization_core::function_ranges::instruction_ranges(
        functions
            .iter()
            .map(|function| function_op_count(function).max(1)),
        Workers::workers(),
    );
    let mut jobs = Vec::with_capacity(ranges.len());
    let mut remaining = functions;
    for (range, _) in ranges {
        let (chunk, tail) = remaining.split_at_mut(range.len());
        jobs.push((range, chunk));
        remaining = tail;
    }
    let mut parts = Workers::map(jobs, |(range, chunk)| {
        let mut modified = Vec::new();
        let mut sites = Vec::new();
        let mut scratch = InlineScratch::default();
        for (caller, function) in range.zip(chunk) {
            if can_fold(function.machine)
                && fold_impossible_cpu_feature_probes_with_scratch(
                    function,
                    target,
                    structural_types,
                    true,
                    &mut scratch,
                )
            {
                modified.push(function.machine);
            }
            let start = sites.len();
            for operation in function.operations() {
                if let Some(machine) = direct_callee_machine(operation)
                    && let Some(&callee) = machine_index.get(&machine)
                {
                    sites.push((caller as u32, callee));
                }
            }
            let row = &mut sites[start..];
            if !row.is_sorted() {
                row.sort_unstable();
            }
        }
        (modified, sites)
    });

    // The inlining budget counts every site. Tarjan needs only one edge
    // per caller and callee, including calls from functions excluded above.
    let mut modified_machines = Vec::new();
    let mut call_site_counts = vec![0; machine_count];
    let mut edge_builder = arena::CsrBuilder::new(machine_count as u32);
    for (modified, sites) in &mut parts {
        modified_machines.append(modified);
        for &(_, callee) in sites.iter() {
            call_site_counts[callee] += 1;
        }
        sites.dedup();
        for &(caller, _) in sites.iter() {
            edge_builder
                .count(caller)
                .expect("call graph caller row within machine count");
        }
    }
    let mut edge_fill = edge_builder
        .start_fill::<usize>()
        .expect("call graph edge count fits in u32");
    for (_, edges) in parts {
        for (caller, callee) in edges {
            edge_fill
                .push(caller, callee)
                .expect("call graph edge scatter matches count pass");
        }
    }
    let edges = edge_fill
        .finish()
        .expect("call graph CSR scatter fills every counted edge");
    (modified_machines, call_site_counts, edges)
}

pub(crate) fn inline_acyclic_calls<Workers: optimization_core::function_ranges::FunctionRanges>(
    plan: &mut AbstractOperationPlan,
    unit: &mut PsiOptimizationUnit,
    lowering_facts: &mut AdmittedLoweringFacts,
    target: target::NativeTarget,
    selections: &OptimizationSelections,
    layouts: &StructuralLayouts<'_>,
) -> Vec<MachineId> {
    let mode = if selections.contains(Optimization::SelectedAcyclicCallInlining) {
        InlineMode::FullAcyclic
    } else if selections.contains(Optimization::SelectedPackedVectorPromotion) {
        InlineMode::SimdLeavesOnly
    } else {
        InlineMode::Off
    };
    if mode == InlineMode::Off || plan.functions.len() < 2 {
        return Vec::new();
    }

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

    let (mut modified_machines, call_site_counts, edges) = prepare_inlining_graph::<Workers>(
        &mut plan.functions,
        &machine_index,
        target,
        plan.structural_types.as_slice(),
        |machine| {
            !lowering_facts.is_assembly_verbatim(machine)
                && lowering_facts.assembly_hardware_entry(machine).is_none()
                && lowering_facts.assembly_call_plan(machine).is_none()
                && !excluded_machines.contains_key(&machine)
        },
    );
    // Tarjan SCC: emits components in reverse topological order (callees before callers!).
    let (sccs, is_cyclic) = tarjan_sccs(machine_count, &edges);
    let mut scc_of = vec![0usize; machine_count];
    for (scc_index, component) in sccs.iter().enumerate() {
        for &member in component {
            scc_of[member] = scc_index;
        }
    }
    let structural_types = plan.structural_types.as_slice();
    let type_index =
        terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(structural_types);
    let pgo_profile = optimization_core::PgoProfile::empty();
    let mut slots: Vec<Option<AbstractFunction>> = plan.functions.drain(..).map(Some).collect();
    let completed: Vec<std::sync::OnceLock<CompletedInline>> = (0..machine_count)
        .map(|_| std::sync::OnceLock::new())
        .collect();

    let inline_one_caller = |caller_idx: usize,
                             caller: &mut AbstractFunction,
                             completed: &[std::sync::OnceLock<CompletedInline>],
                             layouts: &StructuralLayouts<'_>,
                             lowering_facts: &AdmittedLoweringFacts,
                             scratch: &mut InlineScratch|
     -> (Option<CalleeInlineFacts>, bool) {
        let caller_machine = caller.machine;
        if lowering_facts.is_assembly_verbatim(caller_machine)
            || lowering_facts
                .assembly_hardware_entry(caller_machine)
                .is_some()
            || lowering_facts.assembly_call_plan(caller_machine).is_some()
        {
            return (None, false);
        }
        let has_eligible_callee = edges.row(caller_idx as u32).iter().any(|&callee_idx| {
            callee_idx != caller_idx
                && !is_cyclic[callee_idx]
                && completed[callee_idx].get().is_some_and(|done| {
                    let callee = &done.function;
                    let facts = done.facts;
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
            return (None, false);
        }
        let mut caller_ops = function_op_count(caller);
        if caller_ops > SMALL_LEAF_CALLER_MAX_OPS {
            return (None, false);
        }
        let mut caller_local_bytes = callee_non_vector_local_bytes(caller, layouts);
        let mut changed = false;
        let mut caller_became_verbatim = false;
        let mut guard_rounds = 0usize;
        let mut cursor_block = 0usize;
        let mut cursor_op = 0usize;
        let mut id_allocator: Option<IdAllocator> = None;
        scratch.reset_for_caller();
        let mut caller_analysis = CallerInlineAnalysisCache::default();
        loop {
            guard_rounds += 1;
            if guard_rounds > 2048 || caller_ops > SMALL_LEAF_CALLER_MAX_OPS {
                break;
            }
            let next_site = find_next_inline_site(
                caller,
                InlineSearchContext {
                    completed,
                    caller_idx,
                    machine_index: &machine_index,
                    is_cyclic: &is_cyclic,
                    call_site_counts: &call_site_counts,
                    excluded_machines: &excluded_machines,
                    lowering_facts,
                    slice_borrows: &slice_borrows,
                    structural_types,
                    type_index: &type_index,
                    layouts,
                    mode,
                    pgo_profile: &pgo_profile,
                },
                CallerScanState {
                    caller_ops,
                    caller_local_bytes,
                    start_block: cursor_block,
                    start_op: cursor_op,
                },
                scratch,
                &mut caller_analysis,
            );
            let Some(site) = next_site else {
                break;
            };
            let Some(completed_callee) = completed[site.callee_index].get() else {
                break;
            };
            let callee_ref = &completed_callee.function;
            let callee_facts = completed_callee.facts;
            let callee_is_verbatim = lowering_facts.is_assembly_verbatim(callee_ref.machine);
            let callee_has_probe = callee_facts.has_cpu_feature_probe(callee_ref);
            let callee_has_window_stores = callee_facts.has_window_store_ops(callee_ref);
            let callee_has_boundary = callee_facts.has_boundary_call(callee_ref);
            let blocks_before = caller.blocks.len();
            let allocator = id_allocator.get_or_insert_with(|| IdAllocator::from_function(caller));
            if let Some(op_delta) = inline_call_site_with_scratch(
                caller,
                &site,
                callee_ref,
                callee_has_window_stores,
                callee_has_boundary,
                structural_types,
                allocator,
                scratch,
            ) {
                changed = true;
                caller_became_verbatim |= callee_is_verbatim;
                let blocks_after = caller.blocks.len();
                // Single-block splices never alter CFG edges or terminators:
                // block hotness stays identical, and probe-arm guards stay valid
                // unless the spliced callee itself introduced a CpuFeatureProbe.
                // Multi-block splices split `site.block_index` and append new
                // blocks, so invalidate block hotness, and only invalidate
                // probe-arm guards if caller or callee actually has a probe.
                if callee_has_probe || caller_analysis.has_any_probe != Some(false) {
                    apply_pending_caller_substs(caller, scratch);
                }
                if blocks_after != blocks_before {
                    caller_analysis.invalidate_after_multi_block_splice(callee_has_probe);
                } else if callee_has_probe {
                    caller_analysis.invalidate_feature_probes();
                }
                cursor_block = site.block_index;
                cursor_op = site.operation_index;
                caller_ops = (caller_ops as isize + op_delta).max(0) as usize;
                caller_local_bytes = caller_local_bytes.saturating_add(site.local_bytes);
            } else {
                break;
            }
        }
        if !changed {
            return (None, false);
        }
        apply_pending_caller_substs(caller, scratch);
        if !caller_became_verbatim {
            fold_impossible_cpu_feature_probes_with_scratch(
                caller,
                target,
                structural_types,
                false,
                scratch,
            );
            merge_trivial_jump_blocks_with_scratch(caller, scratch);
        }
        if caller.blocks.len() > 1 && !caller.blocks.is_sorted_by_key(|block| block.block) {
            caller.blocks.sort_by_key(|block| block.block);
        }
        caller.inlined_origins.sort_and_dedup();
        caller.place_facts = compute_function_place_facts(caller, structural_types);

        // Only functions that are actually called from acyclic callers and fit
        // within single-site and frame ceilings can ever be inlined upstream.
        if call_site_counts[caller_idx] == 0 || is_cyclic[caller_idx] {
            return (Some(CalleeInlineFacts::default()), caller_became_verbatim);
        }
        let ops = function_op_count(caller);
        let mut facts = CalleeInlineFacts {
            op_count: Some(ops),
            ..CalleeInlineFacts::default()
        };
        if ops > SINGLE_SITE_CALLEE_MAX_OPS || caller.blocks.len() > SINGLE_SITE_CALLEE_MAX_BLOCKS {
            return (Some(facts), caller_became_verbatim);
        }
        let frame_bytes = callee_local_frame_bytes(caller, layouts);
        facts.local_frame_bytes = Some(frame_bytes);
        if frame_bytes > MAX_INLINED_CALLEE_FRAME_BYTES {
            return (Some(facts), caller_became_verbatim);
        }
        // Reclassification can make an existing vector place memory-backed.
        // Also retain the aligned costs of copies introduced at inline sites.
        facts.populate_body_scan(caller, layouts, caller_local_bytes);
        facts.has_cfg_loop = Some(function_has_cfg_loop(caller, Some(&mut scratch.block_pos)));
        facts.sound = Some(
            !excluded_machines.contains_key(&caller.machine)
                && callee_is_sound_to_inline(
                    caller,
                    Some(lowering_facts),
                    &slice_borrows,
                    &type_index,
                ),
        );
        (Some(facts), caller_became_verbatim)
    };

    let finish_one_function = |index: usize,
                               mut function: AbstractFunction,
                               resolver: &StructuralLayouts<'_>,
                               facts_ref: &AdmittedLoweringFacts,
                               scratch: &mut InlineScratch|
     -> CompletedInline {
        let (updated, became_verbatim) = inline_one_caller(
            index,
            &mut function,
            &completed,
            resolver,
            facts_ref,
            scratch,
        );
        let mut facts = CalleeInlineFacts::default();
        let mut changed = false;
        if let Some(updated) = updated {
            changed = true;
            facts = updated;
        } else if call_site_counts[index] != 0
            && !is_cyclic[index]
            && facts.op_count(&function) <= SINGLE_SITE_CALLEE_MAX_OPS
            && function.blocks.len() <= SINGLE_SITE_CALLEE_MAX_BLOCKS
            && facts.local_frame_bytes(&function, resolver) <= MAX_INLINED_CALLEE_FRAME_BYTES
        {
            facts.populate_body_scan(&function, resolver, 0);
            facts.has_cfg_loop = Some(function_has_cfg_loop(
                &function,
                Some(&mut scratch.block_pos),
            ));
            facts.is_sound(
                &function,
                facts_ref,
                &excluded_machines,
                &slice_borrows,
                &type_index,
            );
        }
        CompletedInline {
            function,
            facts,
            changed,
            became_verbatim,
        }
    };

    let worker_count = Workers::workers().min(machine_count);
    if worker_count <= 1 {
        let facts_ref: &AdmittedLoweringFacts = lowering_facts;
        let mut scratch = InlineScratch::default();
        for component in &sccs {
            for &index in component {
                let function = slots[index]
                    .take()
                    .expect("each function exists in exactly one SCC");
                let done = finish_one_function(index, function, layouts, facts_ref, &mut scratch);
                let _ = completed[index].set(done);
            }
        }
    } else {
        // Bottom-up function DAG scheduler: every caller waits only on its
        // distinct acyclic non-same-SCC callees, eliminating all 70+ serial
        // wave join barriers while keeping zero-lock reads of completed
        // callees via `OnceLock` and 100% deterministic output.
        use std::cmp::Reverse;
        use std::collections::BinaryHeap;
        use std::sync::{Condvar, Mutex};

        let mut dep_counts = vec![0u32; machine_count];
        let mut rev_builder = arena::CsrBuilder::new(machine_count as u32);
        for caller_idx in 0..machine_count {
            let caller_scc = scc_of[caller_idx];
            let mut deps = 0u32;
            for &callee_idx in edges.row(caller_idx as u32) {
                if scc_of[callee_idx] != caller_scc && !is_cyclic[callee_idx] {
                    rev_builder
                        .count(callee_idx as u32)
                        .expect("callee row within machine count");
                    deps += 1;
                }
            }
            dep_counts[caller_idx] = deps;
        }
        let mut rev_fill = rev_builder
            .start_fill::<usize>()
            .expect("reverse call graph edge count fits in u32");
        for caller_idx in 0..machine_count {
            let caller_scc = scc_of[caller_idx];
            for &callee_idx in edges.row(caller_idx as u32) {
                if scc_of[callee_idx] != caller_scc && !is_cyclic[callee_idx] {
                    rev_fill
                        .push(callee_idx as u32, caller_idx)
                        .expect("reverse CSR scatter matches count pass");
                }
            }
        }
        let dependents = rev_fill
            .finish()
            .expect("reverse CSR scatter fills every counted edge");

        let op_weights: Vec<usize> = slots
            .iter()
            .map(|slot| function_op_count(slot.as_ref().expect("slot populated")).max(1))
            .collect();
        let mut critical_weight = vec![0usize; machine_count];
        for component in sccs.iter().rev() {
            for &idx in component {
                let mut max_caller_chain = 0usize;
                for &caller_idx in dependents.row(idx as u32) {
                    max_caller_chain = max_caller_chain.max(critical_weight[caller_idx]);
                }
                critical_weight[idx] = op_weights[idx].saturating_add(max_caller_chain);
            }
        }

        const LEAF_OP_LIMIT: usize = 64;
        const LEAF_BATCH: usize = 8;
        struct InlineQueue {
            critical: BinaryHeap<(usize, Reverse<usize>)>,
            leaves: Box<[usize]>,
            leaves_cursor: usize,
            input_slots: Box<[Option<AbstractFunction>]>,
            remaining_deps: Box<[u32]>,
            remaining: usize,
        }
        let mut init_critical = BinaryHeap::with_capacity(machine_count);
        let mut init_leaves = Vec::with_capacity(machine_count);
        for index in 0..machine_count {
            if dep_counts[index] == 0 {
                if dependents.row(index as u32).is_empty() && op_weights[index] <= LEAF_OP_LIMIT {
                    init_leaves.push(index);
                } else {
                    init_critical.push((critical_weight[index], Reverse(index)));
                }
            }
        }
        let queue = Mutex::new(InlineQueue {
            critical: init_critical,
            leaves: init_leaves.into_boxed_slice(),
            leaves_cursor: 0,
            input_slots: slots.into_boxed_slice(),
            remaining_deps: dep_counts.into_boxed_slice(),
            remaining: machine_count,
        });
        let queue_ready = Condvar::new();

        let heavy_workers = (worker_count / 2).clamp(1, 8);
        let facts_ref: &AdmittedLoweringFacts = lowering_facts;
        let resolver = layouts;
        let jobs: Vec<usize> = (0..worker_count).collect();
        Workers::map(jobs, |worker_id| {
            let prefer_critical = worker_id < heavy_workers;
            let mut local_batch: Vec<(usize, AbstractFunction)> = Vec::with_capacity(LEAF_BATCH);
            let mut finished_with_dependents: Vec<usize> = Vec::with_capacity(1);
            let mut scratch = InlineScratch::default();
            let mut done_count = 0usize;
            loop {
                {
                    let mut guard = queue
                        .lock()
                        .unwrap_or_else(|poisoned| poisoned.into_inner());
                    if done_count > 0 {
                        guard.remaining -= done_count;
                        done_count = 0;
                    }
                    let mut pushed_ready = false;
                    for finished_index in finished_with_dependents.drain(..) {
                        for &caller_idx in dependents.row(finished_index as u32) {
                            guard.remaining_deps[caller_idx] -= 1;
                            if guard.remaining_deps[caller_idx] == 0 {
                                guard
                                    .critical
                                    .push((critical_weight[caller_idx], Reverse(caller_idx)));
                                pushed_ready = true;
                            }
                        }
                    }
                    if pushed_ready {
                        queue_ready.notify_all();
                    }
                    loop {
                        if prefer_critical {
                            if let Some((_, Reverse(idx))) = guard.critical.pop() {
                                let func = guard.input_slots[idx]
                                    .take()
                                    .expect("each function dequeued once");
                                local_batch.push((idx, func));
                                break;
                            }
                            while local_batch.len() < LEAF_BATCH
                                && guard.leaves_cursor < guard.leaves.len()
                            {
                                let idx = guard.leaves[guard.leaves_cursor];
                                guard.leaves_cursor += 1;
                                let func = guard.input_slots[idx]
                                    .take()
                                    .expect("each leaf dequeued once");
                                local_batch.push((idx, func));
                            }
                            if !local_batch.is_empty() {
                                break;
                            }
                        } else {
                            while local_batch.len() < LEAF_BATCH
                                && guard.leaves_cursor < guard.leaves.len()
                            {
                                let idx = guard.leaves[guard.leaves_cursor];
                                guard.leaves_cursor += 1;
                                let func = guard.input_slots[idx]
                                    .take()
                                    .expect("each leaf dequeued once");
                                local_batch.push((idx, func));
                            }
                            if !local_batch.is_empty() {
                                break;
                            }
                            if let Some((_, Reverse(idx))) = guard.critical.pop() {
                                let func = guard.input_slots[idx]
                                    .take()
                                    .expect("each function dequeued once");
                                local_batch.push((idx, func));
                                break;
                            }
                        }
                        if guard.remaining == 0 {
                            queue_ready.notify_all();
                            return;
                        }
                        guard = queue_ready
                            .wait(guard)
                            .unwrap_or_else(|poisoned| poisoned.into_inner());
                    }
                }
                while let Some((index, function)) = local_batch.pop() {
                    let done =
                        finish_one_function(index, function, resolver, facts_ref, &mut scratch);
                    let _ = completed[index].set(done);
                    done_count += 1;
                    if !dependents.row(index as u32).is_empty() {
                        finished_with_dependents.push(index);
                    }
                }
            }
        });
    }

    plan.functions = Vec::with_capacity(machine_count);
    for slot in completed {
        let item = slot
            .into_inner()
            .expect("every function restored after DAG inlining");
        if item.became_verbatim {
            lowering_facts.mark_assembly_verbatim(item.function.machine);
        }
        if item.changed {
            modified_machines.push(item.function.machine);
        }
        plan.functions.push(item.function);
    }

    if modified_machines.is_empty() {
        return Vec::new();
    }

    if modified_machines.len() > 1 && !modified_machines.is_sorted() {
        modified_machines.sort_unstable();
    }
    modified_machines.dedup();
    let keep = compute_reachable_machines::<Workers>(plan, lowering_facts, &excluded_machines);
    if let Some(keep) = keep
        && keep.iter().any(|&flag| !flag)
    {
        let mut pruned_machines = Vec::new();
        for (index, function) in plan.functions.iter().enumerate() {
            if !keep[index] {
                pruned_machines.push(function.machine);
            }
        }
        optimization_unit::prune_unreachable_functions_before_refresh::<Workers>(unit, plan, &keep);
        if !pruned_machines.is_empty() {
            pruned_machines.sort_unstable();
            modified_machines.retain(|machine| pruned_machines.binary_search(machine).is_err());
        }
    }
    modified_machines
}

fn compute_reachable_machines<Workers: optimization_core::function_ranges::FunctionRanges>(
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
        {
            roots.push(function.machine);
        }
    }
    compute_reachable_from_roots_in::<Workers>(
        &plan.functions,
        &plan.callables,
        &plan.provider_candidates,
        &roots,
    )
}

#[cfg(test)]
fn compute_reachable_from_roots(
    functions: &[AbstractFunction],
    callables: &terminal_psi::TerminalCallableCatalog,
    provider_candidates: &[terminal_psi::ProviderCandidateConformance],
    roots: &[MachineId],
) -> Option<Vec<bool>> {
    compute_reachable_from_roots_in::<optimization_core::function_ranges::SingleRange>(
        functions,
        callables,
        provider_candidates,
        roots,
    )
}

fn compute_reachable_from_roots_in<Workers: optimization_core::function_ranges::FunctionRanges>(
    functions: &[AbstractFunction],
    callables: &terminal_psi::TerminalCallableCatalog,
    provider_candidates: &[terminal_psi::ProviderCandidateConformance],
    roots: &[MachineId],
) -> Option<Vec<bool>> {
    let function_count = functions.len();
    if function_count <= 1 {
        return None;
    }
    let mut index_by_machine: arena::DirectProbeTable<FastId, u32> =
        arena::DirectProbeTable::with_capacity(function_count);
    for (index, function) in functions.iter().enumerate() {
        index_by_machine.insert(FastId(function.machine.get()), index as u32);
    }
    let mut providers_by_boundary: arena::FlatFnvMap<FastId, Vec<u32>> = arena::FlatFnvMap::new();
    for candidate in provider_candidates {
        let Some(candidate_index) = index_by_machine.get(FastId(candidate.candidate.get())) else {
            continue;
        };
        if let Some(entries) = providers_by_boundary.get_mut(FastId(candidate.boundary.get())) {
            entries.push(candidate_index);
        } else {
            providers_by_boundary.insert(FastId(candidate.boundary.get()), vec![candidate_index]);
        }
    }

    let mut reachable = vec![false; function_count];
    let mut worklist: Vec<usize> = Vec::new();
    for &root in roots {
        if let Some(index_u32) = index_by_machine.get(FastId(root.get())) {
            let index = index_u32 as usize;
            if !reachable[index] {
                reachable[index] = true;
                worklist.push(index);
            }
        }
    }
    if worklist.is_empty() {
        return Some(reachable);
    }

    // Extract deduplicated outgoing machine indices per function in parallel
    // using a single fused operation scan and O(1) `EpochMarks` dedup, then run
    // the graph BFS over the compact flat slices. Missing `SelectMachine`
    // descriptors are flagged per function and checked only when that function
    // is actually reached, preserving exact fail-closed BFS semantics.
    let ranges = optimization_core::function_ranges::instruction_ranges(
        functions
            .iter()
            .map(|function| function_op_count(function).max(1)),
        Workers::workers(),
    );
    let index_ref = &index_by_machine;
    let providers_ref = &providers_by_boundary;
    let chunks = Workers::map(ranges, |(range, _)| {
        let mut marks = arena::EpochMarks::new(function_count);
        let mut chunk_offsets: Vec<u32> = Vec::with_capacity(range.len());
        let mut chunk_missing: Vec<bool> = Vec::with_capacity(range.len());
        let mut chunk_edges: Vec<u32> = Vec::new();
        for function in &functions[range] {
            marks.clear();
            let start = chunk_edges.len();
            let mut missing_descriptor = false;
            'blocks: for block in &function.blocks {
                for operation in &block.operations {
                    if !collect_referenced_machine_indices(
                        operation,
                        callables,
                        index_ref,
                        providers_ref,
                        &mut marks,
                        &mut chunk_edges,
                    ) {
                        missing_descriptor = true;
                        break 'blocks;
                    }
                }
            }
            chunk_offsets.push((chunk_edges.len() - start) as u32);
            chunk_missing.push(missing_descriptor);
        }
        (chunk_offsets, chunk_missing, chunk_edges)
    });

    let total_edges: usize = chunks.iter().map(|chunk| chunk.2.len()).sum();
    let mut edge_offsets: Vec<u32> = Vec::with_capacity(function_count + 1);
    let mut missing_descriptors: Vec<bool> = Vec::with_capacity(function_count);
    let mut edge_targets: Vec<u32> = Vec::with_capacity(total_edges);
    edge_offsets.push(0);
    let mut running = 0u32;
    for (counts, missing, edges) in chunks {
        for count in counts {
            running += count;
            edge_offsets.push(running);
        }
        missing_descriptors.extend(missing);
        edge_targets.extend(edges);
    }

    while let Some(current) = worklist.pop() {
        if missing_descriptors[current] {
            return None;
        }
        let start = edge_offsets[current] as usize;
        let end = edge_offsets[current + 1] as usize;
        for &target_u32 in &edge_targets[start..end] {
            let target = target_u32 as usize;
            if !reachable[target] {
                reachable[target] = true;
                worklist.push(target);
            }
        }
    }
    Some(reachable)
}

/// Exhaustively collect every machine referenced by an `AbstractOperation` in
/// a single fused match (handling both edge cleanup rosters and operation
/// targets without a second 100-variant dispatch). Returns `false` if a
/// `SelectMachine` descriptor is missing so pruning fails closed.
#[inline]
fn collect_referenced_machine_indices(
    operation: &AbstractOperation,
    callables: &terminal_psi::TerminalCallableCatalog,
    index_by_machine: &arena::DirectProbeTable<FastId, u32>,
    providers_by_boundary: &arena::FlatFnvMap<FastId, Vec<u32>>,
    marks: &mut arena::EpochMarks,
    out: &mut Vec<u32>,
) -> bool {
    let mut record = |machine: MachineId| {
        if let Some(index) = index_by_machine.get(FastId(machine.get()))
            && marks.mark(index)
        {
            out.push(index);
        }
    };
    let mut record_cleanup = |actions: &[TerminalAffineCleanupAction]| {
        for action in actions {
            if let Some(machine) = action.invoked_machine() {
                record(machine);
            }
        }
    };
    match operation {
        AbstractOperation::CallStructural {
            callee: AbstractCallTarget::Machine(callee),
            ..
        } => record(*callee),
        AbstractOperation::InvokeNoNormal { callee, .. } => record(*callee),
        AbstractOperation::MachineAddress { machine, .. }
        | AbstractOperation::EstablishNativeCodeLayout { machine, .. } => record(*machine),
        AbstractOperation::SelectMachine { descriptor, .. } => {
            let Some(selected) = callables.descriptor(*descriptor) else {
                return false;
            };
            record(selected.machine);
        }
        AbstractOperation::BoundaryCall { boundary, .. }
        | AbstractOperation::ExternalCompletion { boundary, .. } => {
            if let Some(candidates) = providers_by_boundary.get(FastId(boundary.get())) {
                for &candidate_index in candidates {
                    if marks.mark(candidate_index) {
                        out.push(candidate_index);
                    }
                }
            }
        }
        AbstractOperation::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
            ..
        } => record(*target),
        AbstractOperation::Jump {
            cleanup_actions, ..
        }
        | AbstractOperation::Return {
            cleanup_actions, ..
        }
        | AbstractOperation::ReturnUnit {
            cleanup_actions, ..
        }
        | AbstractOperation::ReturnStructural {
            cleanup_actions, ..
        } => record_cleanup(cleanup_actions),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            record_cleanup(&when_true.cleanup_actions);
            record_cleanup(&when_false.cleanup_actions);
        }
        AbstractOperation::StructuralCase { cases, .. } => {
            for case in cases {
                record_cleanup(&case.cleanup_actions);
            }
        }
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
        | AbstractOperation::WideIntegerConstant { .. }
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
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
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
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => {}
    }
    true
}

fn direct_callee_machine(operation: &AbstractOperation) -> Option<MachineId> {
    match operation {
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
        | AbstractOperation::WideIntegerConstant { .. }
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
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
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
    layouts: &StructuralLayouts<'_>,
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

fn callee_local_frame_bytes(function: &AbstractFunction, layouts: &StructuralLayouts<'_>) -> u64 {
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
                | AbstractOperation::WideIntegerConstant { .. }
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

fn callee_has_cpu_feature_probe(callee: &AbstractFunction) -> bool {
    callee.blocks.iter().any(|block| {
        block.operations.iter().any(|operation| {
            matches!(
                operation,
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::CpuFeatureProbe(_),
                    ..
                }
            )
        })
    })
}

fn callee_has_window_store_ops(callee: &AbstractFunction) -> bool {
    callee.blocks.iter().any(|block| {
        block.operations.iter().any(|operation| {
            matches!(
                operation,
                AbstractOperation::WriteOnlyPrimitiveStore { .. }
                    | AbstractOperation::StructuralScalarFieldStore { .. }
                    | AbstractOperation::MoveStructuralField { .. }
                    | AbstractOperation::StoreStructuralField { .. }
            )
        })
    })
}

fn callee_has_boundary_call(callee: &AbstractFunction) -> bool {
    callee.blocks.iter().any(|block| {
        block.operations.iter().any(|operation| {
            matches!(
                operation,
                AbstractOperation::BoundaryCall { .. }
                    | AbstractOperation::ExternalCompletion { .. }
            )
        })
    })
}

/// Fused single pass collecting `(is_simd_or_bitop, local_bytes, has_cpu_feature_probe,
/// has_window_store_ops, has_boundary_call)` for a candidate callee.
fn scan_callee_body_facts(
    function: &AbstractFunction,
    layouts: &StructuralLayouts<'_>,
) -> (bool, u64, bool, bool, bool) {
    let mut is_simd = function
        .place_facts
        .iter()
        .any(|fact| fact.reg_class.is_vector());
    let mut local_bytes = 0u64;
    let mut local_bytes_overflow = false;
    let mut has_probe = false;
    let mut has_window_store = false;
    let mut has_boundary = false;
    for block in &function.blocks {
        for operation in &block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 100+ variant operation catalog"
            )]
            match operation {
                AbstractOperation::EstablishStructuralLocal { result, .. }
                | AbstractOperation::EstablishZeroedStructural { result, .. }
                | AbstractOperation::EstablishScalarArray { result, .. }
                | AbstractOperation::EstablishStructuralArray { result, .. } => {
                    if !local_bytes_overflow {
                        if let Ok(slot_index) = function
                            .place_facts
                            .binary_search_by_key(&result.place, |fact| fact.place)
                        {
                            if !function.place_facts[slot_index].reg_class.is_vector() {
                                if let Ok(shape) = layouts.shape(result.structural_type) {
                                    if shape.byte_size > 32 {
                                        local_bytes =
                                            local_bytes.saturating_add(u64::from(shape.byte_size));
                                    }
                                } else {
                                    local_bytes = u64::MAX;
                                    local_bytes_overflow = true;
                                }
                            }
                        } else {
                            local_bytes = u64::MAX;
                            local_bytes_overflow = true;
                        }
                    }
                }
                AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::IntegerBitOp { .. } => {
                    is_simd = true;
                }
                AbstractOperation::RegisterAccess { event, .. } => {
                    if matches!(event, RegisterAccessEvent::CpuFeatureProbe(_)) {
                        has_probe = true;
                    }
                }
                AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::StoreStructuralField { .. } => {
                    has_window_store = true;
                }
                AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::ExternalCompletion { .. } => {
                    has_boundary = true;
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
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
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
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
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
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
        }
    }
    (
        is_simd,
        local_bytes,
        has_probe,
        has_window_store,
        has_boundary,
    )
}

#[derive(Default)]
struct CallerInlineAnalysisCache {
    has_any_probe: Option<bool>,
    feature_probe_arms: Option<Option<Vec<bool>>>,
    block_hotness: Option<Vec<CallSiteHotness>>,
}

impl CallerInlineAnalysisCache {
    fn invalidate_after_multi_block_splice(&mut self, callee_has_probe: bool) {
        self.block_hotness = None;
        if callee_has_probe || self.has_any_probe != Some(false) {
            self.feature_probe_arms = None;
            self.has_any_probe = None;
        }
    }

    fn invalidate_feature_probes(&mut self) {
        self.feature_probe_arms = None;
        self.has_any_probe = None;
    }

    fn feature_probe_arms(
        &mut self,
        caller: &AbstractFunction,
        block_pos: &mut arena::DirectProbeTable<FastId, u32>,
    ) -> Option<&[bool]> {
        if self.feature_probe_arms.is_none() {
            let (any_probe, arms) =
                compatibility::collect_feature_probe_branch_blocks_with_scratch(caller, block_pos);
            self.has_any_probe = Some(any_probe);
            self.feature_probe_arms = Some(arms);
        }
        self.feature_probe_arms
            .as_ref()
            .and_then(|opt| opt.as_deref())
    }

    fn block_hotness(
        &mut self,
        caller: &AbstractFunction,
        pgo_profile: &optimization_core::PgoProfile,
        block_pos: &mut arena::DirectProbeTable<FastId, u32>,
    ) -> &[CallSiteHotness] {
        self.block_hotness
            .get_or_insert_with(|| compute_caller_block_hotness(caller, pgo_profile, block_pos))
            .as_slice()
    }
}

fn compute_caller_block_hotness(
    caller: &AbstractFunction,
    pgo_profile: &optimization_core::PgoProfile,
    index_by_id: &mut arena::DirectProbeTable<FastId, u32>,
) -> Vec<CallSiteHotness> {
    let block_count = caller.blocks.len();
    let machine_id = caller.machine.get();
    let has_empirical = pgo_profile.has_machine(machine_id);
    if block_count == 0 {
        return Vec::new();
    }
    if block_count == 1 && !has_empirical {
        return vec![CallSiteHotness::Warm];
    }

    index_by_id.clear();
    for (block_index, block) in caller.blocks.iter().enumerate() {
        index_by_id.insert(FastId(block.block.get()), block_index as u32);
    }
    let entry_index = index_by_id.get(FastId(caller.entry.get())).unwrap_or(0) as usize;

    let mut succ_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
    let mut succ_targets: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
    let mut pred_counts = vec![0u32; block_count];
    let mut is_cold = vec![false; block_count];
    let mut any_directly_cold = false;
    let mut scratch_targets = Vec::new();

    succ_offsets.push(0);
    for (source_index, block) in caller.blocks.iter().enumerate() {
        if source_index != entry_index
            && matches!(
                block.operations.last(),
                Some(
                    AbstractOperation::Crash { .. }
                        | AbstractOperation::InvokeNoNormal { .. }
                        | AbstractOperation::EliminateEmpty { .. }
                        | AbstractOperation::PrivilegeExit { .. }
                )
            )
        {
            is_cold[source_index] = true;
            any_directly_cold = true;
        }
        scratch_targets.clear();
        block_successor_targets(block, &mut scratch_targets);
        for &target_id in &scratch_targets {
            if let Some(target_u32) = index_by_id.get(FastId(target_id.get())) {
                succ_targets.push(target_u32);
                pred_counts[target_u32 as usize] += 1;
            }
        }
        succ_offsets.push(succ_targets.len() as u32);
    }

    // Detect cycle membership via DFS back-edges first so we can skip building
    // the predecessor CSR altogether on acyclic, non-cold functions.
    let mut in_loop = vec![false; block_count];
    let mut visit_state = vec![0u8; block_count];
    let mut back_edges: Vec<(u32, u32)> = Vec::new();
    let mut dfs_stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    dfs_stack.push((entry_index as u32, succ_offsets[entry_index]));
    visit_state[entry_index] = 1;
    while let Some((source_u32, cursor)) = dfs_stack.pop() {
        let source_block = source_u32 as usize;
        let end = succ_offsets[source_block + 1];
        if cursor < end {
            dfs_stack.push((source_u32, cursor + 1));
            let target_u32 = succ_targets[cursor as usize];
            let target_block = target_u32 as usize;
            match visit_state[target_block] {
                0 => {
                    visit_state[target_block] = 1;
                    dfs_stack.push((target_u32, succ_offsets[target_block]));
                }
                1 => back_edges.push((source_u32, target_u32)),
                _ => {}
            }
        } else {
            visit_state[source_block] = 2;
        }
    }

    if any_directly_cold || !back_edges.is_empty() {
        let mut pred_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
        pred_offsets.push(0);
        let mut total_preds = 0u32;
        for &count in &pred_counts {
            total_preds += count;
            pred_offsets.push(total_preds);
        }
        let mut pred_targets = vec![0u32; total_preds as usize];
        let mut pred_cursor = pred_offsets[..block_count].to_vec();
        for source_index in 0..block_count {
            let start = succ_offsets[source_index] as usize;
            let end = succ_offsets[source_index + 1] as usize;
            for &target_u32 in &succ_targets[start..end] {
                let target_index = target_u32 as usize;
                let slot = pred_cursor[target_index] as usize;
                pred_targets[slot] = source_index as u32;
                pred_cursor[target_index] = (slot + 1) as u32;
            }
        }

        // Kahn backward cold propagation preserving entry.
        if any_directly_cold {
            let mut remaining_warm = vec![0u32; block_count];
            let mut worklist: Vec<u32> = Vec::new();
            for block_index in 0..block_count {
                remaining_warm[block_index] =
                    succ_offsets[block_index + 1] - succ_offsets[block_index];
                if is_cold[block_index] {
                    worklist.push(block_index as u32);
                }
            }
            while let Some(cold_u32) = worklist.pop() {
                let cold_block = cold_u32 as usize;
                let start = pred_offsets[cold_block] as usize;
                let end = pred_offsets[cold_block + 1] as usize;
                for &pred_u32 in &pred_targets[start..end] {
                    let predecessor = pred_u32 as usize;
                    if predecessor == entry_index || is_cold[predecessor] {
                        continue;
                    }
                    if remaining_warm[predecessor] > 0 {
                        remaining_warm[predecessor] -= 1;
                        if remaining_warm[predecessor] == 0 {
                            is_cold[predecessor] = true;
                            worklist.push(pred_u32);
                        }
                    }
                }
            }
        }

        if !back_edges.is_empty() {
            back_edges.sort_unstable_by_key(|&(source, header)| (header, source));
            let mut forward_stamp = vec![0u32; block_count];
            let mut loop_mark = vec![0u32; block_count];
            let mut stamp = 0u32;
            let mut walk_stack: Vec<u32> = Vec::new();
            let mut edge_index = 0usize;
            while edge_index < back_edges.len() {
                let header_u32 = back_edges[edge_index].1;
                let header = header_u32 as usize;
                stamp = stamp.saturating_add(1);
                forward_stamp[header] = stamp;
                walk_stack.clear();
                walk_stack.push(header_u32);
                while let Some(node_u32) = walk_stack.pop() {
                    let node = node_u32 as usize;
                    let start = succ_offsets[node] as usize;
                    let end = succ_offsets[node + 1] as usize;
                    for &succ_u32 in &succ_targets[start..end] {
                        let successor = succ_u32 as usize;
                        if forward_stamp[successor] != stamp {
                            forward_stamp[successor] = stamp;
                            walk_stack.push(succ_u32);
                        }
                    }
                }
                loop_mark[header] = stamp;
                in_loop[header] = true;
                while edge_index < back_edges.len() && back_edges[edge_index].1 == header_u32 {
                    let latch_u32 = back_edges[edge_index].0;
                    let latch = latch_u32 as usize;
                    edge_index += 1;
                    if forward_stamp[latch] == stamp && loop_mark[latch] != stamp {
                        loop_mark[latch] = stamp;
                        in_loop[latch] = true;
                        walk_stack.push(latch_u32);
                    }
                }
                while let Some(node_u32) = walk_stack.pop() {
                    let node = node_u32 as usize;
                    let start = pred_offsets[node] as usize;
                    let end = pred_offsets[node + 1] as usize;
                    for &pred_u32 in &pred_targets[start..end] {
                        let predecessor = pred_u32 as usize;
                        if forward_stamp[predecessor] == stamp && loop_mark[predecessor] != stamp {
                            loop_mark[predecessor] = stamp;
                            in_loop[predecessor] = true;
                            walk_stack.push(pred_u32);
                        }
                    }
                }
            }
        }
    }

    let mut result = vec![CallSiteHotness::Warm; block_count];
    for block_index in 0..block_count {
        if is_cold[block_index] {
            result[block_index] = CallSiteHotness::Cold;
        } else if in_loop[block_index] {
            result[block_index] = CallSiteHotness::Hot;
        }
    }

    if has_empirical {
        let machine_max = pgo_profile.machine_max_count(machine_id).unwrap_or(0);
        if machine_max > 0 {
            for (block_index, slot) in result.iter_mut().enumerate() {
                let Some(sample_count) =
                    pgo_profile.block_execution_count(machine_id, block_index as u32)
                else {
                    continue;
                };
                if sample_count == 0 || sample_count.saturating_mul(20) < machine_max {
                    *slot = CallSiteHotness::Cold;
                } else if sample_count >= 16
                    && (sample_count.saturating_mul(5) >= machine_max || in_loop[block_index])
                {
                    *slot = CallSiteHotness::Hot;
                } else {
                    *slot = CallSiteHotness::Warm;
                }
            }
        }
    }
    result
}

fn function_has_cfg_loop(
    function: &AbstractFunction,
    scratch_block_pos: Option<&mut arena::DirectProbeTable<FastId, u32>>,
) -> bool {
    let block_count = function.blocks.len();
    if block_count == 0 {
        return false;
    }
    if block_count == 1 {
        let single_id = function.blocks[0].block;
        let mut targets = Vec::new();
        block_successor_targets(&function.blocks[0], &mut targets);
        return targets.contains(&single_id);
    }
    let mut owned_map;
    let index_by_id = match scratch_block_pos {
        Some(existing) => {
            existing.clear();
            existing
        }
        None => {
            owned_map = arena::DirectProbeTable::with_capacity(block_count);
            &mut owned_map
        }
    };
    for (block_index, block) in function.blocks.iter().enumerate() {
        index_by_id.insert(FastId(block.block.get()), block_index as u32);
    }
    let mut succ_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
    let mut succ_targets: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
    let mut targets = Vec::new();
    succ_offsets.push(0);
    for block in &function.blocks {
        targets.clear();
        block_successor_targets(block, &mut targets);
        for &target_id in &targets {
            if let Some(target_idx) = index_by_id.get(FastId(target_id.get())) {
                succ_targets.push(target_idx);
            }
        }
        succ_offsets.push(succ_targets.len() as u32);
    }
    let mut state = vec![0u8; block_count];
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    for start in 0..block_count {
        if state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start as u32, succ_offsets[start]));
        while let Some((node_u32, cursor)) = stack.last_mut() {
            let node = *node_u32 as usize;
            if *cursor < succ_offsets[node + 1] {
                let next_u32 = succ_targets[*cursor as usize];
                *cursor += 1;
                let next = next_u32 as usize;
                if state[next] == 1 {
                    return true;
                }
                if state[next] == 0 {
                    state[next] = 1;
                    stack.push((next_u32, succ_offsets[next]));
                }
            } else {
                state[node] = 2;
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
        root: Option<StructuralScalarStoreDestination>,
    },
    Fresh(PlaceId),
}

struct Remapper<'a> {
    structural_types: &'a [StructuralTypeDeclaration],
    value_map: &'a arena::DirectProbeTable<FastId, u64>,
    place_map: &'a EpochValueMap<PlaceSubst>,
    op_map: &'a arena::DirectProbeTable<FastId, u64>,
    edge_map: &'a arena::DirectProbeTable<FastId, u64>,
    block_map: &'a arena::DirectProbeTable<FastId, u64>,
    new_window_roots: &'a EpochValueMap<StructuralScalarStoreDestination>,
    pending_value_substs: &'a PendingValueSubsts,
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
    apply_pending_caller_substs, fold_impossible_cpu_feature_probes_with_scratch,
    inline_call_site_with_scratch, merge_trivial_jump_blocks_with_scratch,
};
#[cfg(test)]
use inline_site::{
    fold_impossible_cpu_feature_probes, inline_call_site, merge_trivial_jump_blocks,
};
