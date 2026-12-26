// Pure analysis and planning pipeline for runtime stack-slot spilling.
//
// `derive_runtime_spill_with_excluded_slots` drives the full derivation without
// mutating the `SelectedInstructionPlan`:
// 1. `uses::collect_victim_uses` validates victim lineage and scans every
//    definition, redefinition, use, structural binding, and self-pass back-edge.
// 2. `constraints::verify_spill_constraints` selects the target `SpillTransferKind`
//    (`Word`, `FloatWordDirectFrame`, carrier-converted float, or `Packed128`/`256`/`512`)
//    and computes effective reload/store clobbers.
// 3. After charging the work budget and checking dominated uses, `reload_spans`
//    computes shared-reload eligibility and span-close points, `structural_uses`
//    matches edge-transfer chunk loads, `retain_immediate_post_def_uses` keeps
//    adjacent uses live to avoid back-to-back store/reload pairs, and
//    `call_boundary` plans call-free splits and loop-preheader hoists.
// 4. `unit_effects::preserve_or_defer_live_units` guards live clobbered units,
//    and `slot::assign` assigns reusable 8-byte slots or a private slot.

// Scope boundary: this module only derives `RuntimeSpillDerivation`; applying
// the stores, reloads, elisions, and settlement remaps lives in `rewrite.rs`.

mod call_boundary;
mod constraints;
mod reload_spans;
mod structural_uses;
mod uses;

/// Promotion and streaming change how the bytes move, but all three
/// retain the same source, destination and count operand positions.
fn is_byte_copy(kind: selected_instructions::SelectedInstructionKind) -> bool {
    use selected_instructions::SelectedInstructionKind;
    matches!(
        kind,
        SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::VectorCopyBytes
            | SelectedInstructionKind::StreamingCopy
    )
}

pub(crate) use call_boundary::{CallBoundarySnapshot, HoistedLoopReload};
pub(crate) use constraints::{SpillAccessConstraints, SpillTransferKind, verify_spill_constraints};
pub(crate) use reload_spans::ReloadSpanSnapshot;
pub(crate) use uses::is_foreign_call_return_transport;

/// Sparse flat CSR storing per-block item slices only for blocks that have at least one item.
/// Blocks must be finalized in strictly ascending `block_index` order.
#[derive(Debug, Default)]
pub(crate) struct SparseBlockLists<T> {
    items: Vec<T>,
    block_ranges: Vec<(u32, u32, u32)>, // `(block_index, start, end)` in strictly ascending `block_index` order.
}

impl<T> SparseBlockLists<T> {
    pub(crate) fn empty() -> Self {
        Self {
            items: Vec::new(),
            block_ranges: Vec::new(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub(crate) fn block_slice(&self, block_index: usize) -> &[T] {
        let Ok(block_u32) = u32::try_from(block_index) else {
            return &[];
        };
        match self.block_ranges.as_slice() {
            [] => &[],
            [(single_block, start, end)] => {
                if *single_block == block_u32 {
                    &self.items[*start as usize..*end as usize]
                } else {
                    &[]
                }
            }
            ranges => match ranges.binary_search_by_key(&block_u32, |&(block, _, _)| block) {
                Ok(position) => {
                    let (_, start, end) = ranges[position];
                    &self.items[start as usize..end as usize]
                }
                Err(_) => &[],
            },
        }
    }

    pub(crate) fn from_sorted_pairs(pairs: Vec<(usize, T)>) -> Self {
        let mut items = Vec::with_capacity(pairs.len());
        let mut block_ranges = Vec::new();
        let mut iter = pairs.into_iter().peekable();
        while let Some(&(block_index, _)) = iter.peek() {
            let block_u32 = u32::try_from(block_index).expect("block index fits in u32");
            let start = u32::try_from(items.len()).expect("block range start fits in u32");
            while let Some((current_block, value)) = iter.next_if(|(b, _)| *b == block_index) {
                let _ = current_block;
                items.push(value);
            }
            let end = u32::try_from(items.len()).expect("block range end fits in u32");
            block_ranges.push((block_u32, start, end));
        }
        Self {
            items,
            block_ranges,
        }
    }

    #[inline]
    pub(super) fn begin_block(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub(super) fn push_item(&mut self, item: T) {
        self.items.push(item);
    }

    #[inline]
    pub(super) fn current_block_last(&self, block_start: usize) -> Option<&T> {
        if self.items.len() > block_start {
            self.items.last()
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn finish_block(&mut self, block_index: usize, block_start: usize) {
        let block_end = self.items.len();
        if block_end > block_start {
            let block_u32 = u32::try_from(block_index).expect("block index fits in u32");
            let start_u32 = u32::try_from(block_start).expect("block range start fits in u32");
            let end_u32 = u32::try_from(block_end).expect("block range end fits in u32");
            debug_assert!(
                self.block_ranges
                    .last()
                    .is_none_or(|&(prev_block, _, _)| prev_block < block_u32)
            );
            self.block_ranges.push((block_u32, start_u32, end_u32));
        }
    }
}

impl<T: Copy> SparseBlockLists<T> {
    #[inline]
    pub(super) fn extend_from_slice(&mut self, slice: &[T]) {
        self.items.extend_from_slice(slice);
    }
}

impl<T: Ord> SparseBlockLists<T> {
    pub(super) fn finish_block_sorted_dedup(&mut self, block_index: usize, block_start: usize) {
        let block_end = self.items.len();
        if block_end == block_start {
            return;
        }
        if block_end - block_start > 1 {
            let tail = &mut self.items[block_start..block_end];
            tail.sort_unstable();
            let mut write_offset = 1usize;
            for read_offset in 1..tail.len() {
                if tail[read_offset] != tail[write_offset - 1] {
                    if write_offset != read_offset {
                        tail.swap(write_offset, read_offset);
                    }
                    write_offset += 1;
                }
            }
            self.items.truncate(block_start + write_offset);
        }
        let final_end = self.items.len();
        let block_u32 = u32::try_from(block_index).expect("block index fits in u32");
        let start_u32 = u32::try_from(block_start).expect("block range start fits in u32");
        let end_u32 = u32::try_from(final_end).expect("block range end fits in u32");
        debug_assert!(
            self.block_ranges
                .last()
                .is_none_or(|&(prev_block, _, _)| prev_block < block_u32)
        );
        self.block_ranges.push((block_u32, start_u32, end_u32));
    }
}

/// Sentinel stored in `StorageDefinition::anchor` when a definition has no instruction anchor
/// (e.g. `StoragePosition::BlockStart`).
pub(crate) const NO_DEFINITION_ANCHOR: u32 = u32::MAX;

#[inline]
pub(crate) fn encode_definition_anchor(anchor: Option<usize>) -> Result<u32, RuntimeSpillError> {
    let Some(inst_index) = anchor else {
        return Ok(NO_DEFINITION_ANCHOR);
    };
    u32::try_from(inst_index)
        .ok()
        .filter(|&slot| slot != NO_DEFINITION_ANCHOR)
        .ok_or(RuntimeSpillError::IdentityOverflow)
}

#[inline]
pub(crate) fn decode_definition_anchor(slot: u32) -> Option<usize> {
    (slot != NO_DEFINITION_ANCHOR).then_some(slot as usize)
}

/// Compact per-block register instruction span and spill flags (12 bytes).
/// `start == u32::MAX` encodes `None` for the span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegisterInstructionSpan {
    start: u32, // First instruction index touching the victim, or `u32::MAX` for `None`.
    end: u32,   // Last instruction index touching the victim (inclusive).
    has_interior: bool, // True when another reference lies strictly between `start` and `end`.
    pub shared_reload: bool, // True when unpinned uses in this block can share one reload until a span close.
    pub retained_end_of_block: bool, // True when unpinned end-of-block uses stay on the original register (call-boundary split).
}

impl RegisterInstructionSpan {
    pub(crate) const NONE: Self = Self {
        start: u32::MAX,
        end: u32::MAX,
        has_interior: false,
        shared_reload: false,
        retained_end_of_block: false,
    };

    #[inline]
    pub(crate) fn from_detail(
        detail: Option<(usize, usize, bool)>,
    ) -> Result<Self, RuntimeSpillError> {
        let Some((start, end, has_interior)) = detail else {
            return Ok(Self::NONE);
        };

        let start = u32::try_from(start)
            .ok()
            .filter(|&slot| slot != u32::MAX)
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
        let end = u32::try_from(end).map_err(|_| RuntimeSpillError::IdentityOverflow)?;
        Ok(Self {
            start,
            end,
            has_interior,
            shared_reload: false,
            retained_end_of_block: false,
        })
    }

    #[inline]
    pub(crate) fn as_tuple(self) -> Option<(usize, usize, bool)> {
        (self.start != u32::MAX).then_some((
            self.start as usize,
            self.end as usize,
            self.has_interior,
        ))
    }
}

use super::{
    BitsConversion, BlockDominance, RuntimeSpillError, RuntimeSpillSpanPolicy, SelfPassBackEdge,
    SpillWidth, StorageDefinition, StructuralArgumentUse, VictimLineage, next_instruction_id,
    next_register_id, require_defined_uses, require_dominated_uses, slot, unit_effects,
};
use crate::register_mask::RegisterMask;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint};
use selected_instructions::{SelectedInstructionId, VirtualRegister, VirtualRegisterId};
use semantic_vocabulary::{EdgeId, IntegerSign, IntegerType, ScalarType};

pub(crate) struct RuntimeSpillDerivation<'env> {
    pub block_count: usize,
    pub use_blocks: Vec<usize>, // Strictly ascending block indices with at least one reloaded use.
    pub dedicated_tie_uses: SparseBlockLists<(usize, u16)>, // `(inst_idx, operand)` early-clobber tied uses that must not share a reload.
    pub span_closes: SparseBlockLists<usize>, // Instruction indices that close an open shared reload span.
    pub register_instruction_spans: Vec<RegisterInstructionSpan>, // Per-block span, `shared_reload`, and `retained_end_of_block` flags.
    pub crossed_unit_write: bool,
    pub has_established_store_retains: bool, // True if any `FrameAddress` establishing store kept the original register.
    pub has_retained_end_of_block: bool,     // True if any block sets `retained_end_of_block`.
    pub retained_uses: Vec<(SelectedInstructionId, u16)>, // Sorted `(inst_id, operand)` pairs that keep the original victim register.
    pub hoisted_loop_reloads: Vec<HoistedLoopReload>,
    pub victim: VirtualRegister,
    pub lineage: VictimLineage,
    pub reload_provenance: selected_instructions::SelectedInstructionProvenance,
    pub address_scalar_type: ScalarType,
    pub definitions: Vec<StorageDefinition>,
    pub self_pass_edges: Vec<SelfPassBackEdge>,
    pub assignment: slot::Assignment,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub resident_bindings: Vec<(EdgeId, usize)>, // Sorted `(edge, binding_index)` self-resident descriptor bindings left untouched.
    pub first_instruction: u32,
    pub first_register: u32,
    pub address: &'env RegisterInstructionConstraint,
    pub load: &'env RegisterInstructionConstraint,
    pub store: &'env RegisterInstructionConstraint,
    pub direct_frame_load: bool,
    pub direct_frame_store: bool,
    pub direct_float_frame: bool,
    pub transfer_kind: SpillTransferKind,
    pub carrier_class: RegisterClassId,
    pub bits_conversion: Option<BitsConversion<'env>>,
    pub width: SpillWidth,
}

#[derive(Clone, Copy)]
pub(crate) struct RuntimeSpillOptions<'a> {
    pub(crate) span_policy: RuntimeSpillSpanPolicy,
    pub(crate) budget: optimization_core::OptimizationWorkBudget,
    pub(crate) pressure_block: Option<selected_instructions::SelectedBlockId>,
    pub(crate) excluded_slots: &'a [selected_instructions::LocalStorageSlotId],
    pub(crate) ranges: Option<&'a selected_instructions::FunctionLiveRanges>,
}

pub(crate) fn derive_runtime_spill<'env>(
    source: &impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'env ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    budget: optimization_core::OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<RuntimeSpillDerivation<'env>, RuntimeSpillError> {
    derive_runtime_spill_with_excluded_slots(
        source,
        function_index,
        register,
        environment,
        dominance,
        RuntimeSpillOptions {
            span_policy,
            budget,
            pressure_block: None,
            excluded_slots: &[],
            ranges: None,
        },
    )
}

pub(crate) fn derive_runtime_spill_with_excluded_slots<'env>(
    source: &impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'env ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
    options: RuntimeSpillOptions<'_>,
) -> Result<RuntimeSpillDerivation<'env>, RuntimeSpillError> {
    derive_runtime_spill_with_scratch(
        source,
        function_index,
        register,
        environment,
        dominance,
        options,
        None,
    )
}

pub(crate) fn derive_runtime_spill_with_scratch<'env>(
    source: &impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'env ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
    options: RuntimeSpillOptions<'_>,
    slot_scratch: Option<&mut slot::BatchSlotReuseScratch>,
) -> Result<RuntimeSpillDerivation<'env>, RuntimeSpillError> {
    let RuntimeSpillOptions {
        span_policy,
        budget,
        excluded_slots,
        pressure_block,
        ranges,
    } = options;
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeSpillError::SourceMismatch
        })?;
    if dominance.function() != function_index {
        return Err(RuntimeSpillError::SourceMismatch);
    }
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| RuntimeSpillError::UnsupportedValue)?;
    let mut scanned = uses::collect_victim_uses(function, register, environment, dominance)?;
    let checked = constraints::verify_spill_constraints(
        environment,
        scanned.victim,
        scanned.width,
        scanned.scalar_float_scratch_def,
    )?;
    let packed = scanned.width.is_packed();
    let function_scan = crate::allocation::rewrites::function_scan(function)
        .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let mut steps =
        crate::allocation::rewrites::rewrite_scan(plan, function)
            .and_then(|total| {
                total.checked_add(scanned.uses.checked_mul(
                    if checked.bits_conversion.is_some() {
                        6
                    } else {
                        4
                    },
                )?)
            })
            .and_then(|total| {
                total.checked_add(scanned.structural_uses.len().checked_mul(
                    if checked.bits_conversion.is_some() {
                        6
                    } else {
                        4
                    },
                )?)
            })
            .and_then(|total| {
                total.checked_add(scanned.definitions.len().checked_mul(checked.store_cost)?)
            })
            .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
            .and_then(|total| total.checked_add(function_scan))
            .and_then(|total| {
                total.checked_add(if checked.has_access_clobbers {
                    function_scan
                } else {
                    0
                })
            })
            .and_then(|total| total.checked_add(function.memory_accesses.len().checked_mul(3)?))
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let charged =
        |count: usize| u64::try_from(count).map_err(|_| RuntimeSpillError::IdentityOverflow);
    let ceiling = crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
        .ok_or(RuntimeSpillError::IdentityOverflow)?
        .validation_steps();
    if charged(steps)? > ceiling {
        return Err(RuntimeSpillError::WorkBudgetExceeded);
    }
    if scanned.has_pre_origin_use_in_def_block
        || require_dominated_uses(
            dominance,
            function_index,
            function,
            scanned.block_index,
            &scanned.use_blocks,
        )
        .is_err()
    {
        if scanned.definitions.len() <= 1 {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        require_defined_uses(
            dominance,
            function_index,
            function,
            &scanned.definitions,
            &scanned.use_blocks,
            &scanned.use_positions,
            &scanned.retained_uses,
            &scanned.structural_uses,
        )?;
    }
    let first_instruction =
        next_instruction_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let first_register = next_register_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let function_arc = plan.functions.shared_at(function_index);
    let mut slot_scratch = slot_scratch;
    if let Some(reuse) = slot_scratch.as_deref_mut() {
        reuse.prepare_snapshot_tables(function_arc.as_ref());
    }
    let spans = reload_spans::plan_reload_spans_with_snapshot(
        function,
        environment,
        span_policy,
        &checked,
        &scanned,
        ranges,
        slot_scratch
            .as_deref_mut()
            .map(|reuse| &mut reuse.reload_span_snapshot),
    );
    structural_uses::resolve_structural_uses(
        function,
        register,
        function_scan,
        ceiling,
        &mut steps,
        &mut scanned.structural_uses,
        &mut scanned.use_positions,
        &spans.shared_reload,
        &spans.span_closes,
    )?;
    for definition in &mut scanned.definitions {
        let anchor = match definition.position {
            super::StoragePosition::AfterInstruction(anchor)
            | super::StoragePosition::AfterUseDef {
                instruction: anchor,
                ..
            } => function
                .blocks
                .instruction_index_in_block(definition.block_index, anchor),
            super::StoragePosition::BlockStart => None,
        };
        definition.anchor = encode_definition_anchor(anchor)?;
    }
    let has_established_store_retains = !scanned.retained_uses.is_empty();
    let store_writes_victim_class = {
        let physical = environment.physical().model();
        let mut store_write_mask = RegisterMask::EMPTY;
        let mut has_high_unit = false;
        for &unit in checked
            .store_clobbers
            .iter()
            .chain(&checked.address.clobbers)
            .chain(&checked.store.implicit_defs)
            .chain(&checked.address.implicit_defs)
        {
            if usize::from(unit.0) < RegisterMask::CAPACITY {
                store_write_mask.set(usize::from(unit.0));
            } else {
                has_high_unit = true;
            }
        }
        if store_write_mask == RegisterMask::EMPTY && !has_high_unit {
            physical
                .classes
                .iter()
                .all(|row| row.id != scanned.victim.class)
        } else {
            physical
                .classes
                .iter()
                .find(|row| row.id == scanned.victim.class)
                .is_none_or(|row| {
                    row.views.iter().any(|view_id| {
                        physical
                            .views
                            .get(usize::from(view_id.0))
                            .is_some_and(|view| {
                                view.id == *view_id
                                    && view.allocatable
                                    && view.units.iter().chain(&view.write_units).any(|unit| {
                                        if usize::from(unit.0) < RegisterMask::CAPACITY {
                                            store_write_mask.contains(usize::from(unit.0))
                                        } else {
                                            has_high_unit
                                                && (checked.store_clobbers.contains(unit)
                                                    || checked.address.clobbers.contains(unit)
                                                    || checked.store.implicit_defs.contains(unit)
                                                    || checked.address.implicit_defs.contains(unit))
                                        }
                                    })
                            })
                    })
                })
        }
    };
    // Retain immediate post-definition uses before slot assignment and remove
    // them from `use_positions` so `slot::assign` computes emitted reload
    // positions from the exact uses that `rewrite` will actually reload.
    if span_policy != RuntimeSpillSpanPolicy::PerUse && !store_writes_victim_class {
        let retention_context = ImmediatePostDefRetentionContext {
            function,
            register,
            victim: scanned.victim,
            definitions: &scanned.definitions,
            self_pass_edges: &scanned.self_pass_edges,
            structural_uses: &scanned.structural_uses,
            dedicated_tie_uses: &scanned.dedicated_tie_uses,
            shared_reload: &spans.shared_reload,
            span_closes: &spans.span_closes,
        };
        retain_immediate_post_def_uses(
            &retention_context,
            scanned.uses,
            &mut scanned.use_positions,
            &mut scanned.retained_uses,
        );
    }
    let call_boundary = if span_policy != RuntimeSpillSpanPolicy::PerUse
        && !store_writes_victim_class
        && !checked.has_access_clobbers
        && checked.direct_frame_load
        && checked.direct_frame_store
        && checked.bits_conversion.is_none()
        && scanned.self_pass_edges.is_empty()
        && scanned.structural_uses.is_empty()
        && scanned.resident_bindings.is_empty()
    {
        call_boundary::plan_call_boundary_and_loop_hoists_with_snapshot(
            function,
            register,
            scanned.victim,
            &scanned.definitions,
            &scanned.dedicated_tie_uses,
            dominance,
            &mut scanned.use_positions,
            &mut scanned.retained_uses,
            pressure_block,
            slot_scratch
                .as_deref_mut()
                .map(|reuse| &mut reuse.call_boundary_snapshot),
        )
    } else {
        call_boundary::CallBoundaryPlan::empty()
    };
    unit_effects::preserve_or_defer_live_units(
        function_index,
        function,
        register,
        &mut scanned.definitions,
        &scanned.self_pass_edges,
        &scanned.use_positions,
        &checked.reload_clobbers,
        &checked.store_clobbers,
    )?;
    // Shared slots hold 8 bytes, so a packed vector keeps a private slot.
    let reuse_slots = !packed
        && function
            .local_storage_slots
            .len()
            .checked_mul(function_scan)
            .and_then(|slot_scan| steps.checked_add(slot_scan))
            .map(charged)
            .transpose()?
            .is_some_and(|total| total <= ceiling);
    let has_retained_end_of_block = !call_boundary.retained_end_of_block.is_empty();
    let victim_dead_after_spill = scanned.retained_uses.is_empty()
        && !has_retained_end_of_block
        && scanned.resident_bindings.is_empty()
        && scanned.self_pass_edges.is_empty();
    let assignment = slot::assign(slot::SlotAssignmentRequest {
        function,
        function_arc: function_arc.as_ref(),
        victim: register,
        definitions: &scanned.definitions,
        uses: &scanned.use_positions,
        shared_reload: &spans.shared_reload,
        span_closes: &spans.span_closes,
        dominance,
        victim_dead_after_spill,
        reuse_slots,
        excluded_slots,
        slot_scratch,
    });
    for (block_index, span) in scanned.register_instruction_spans.iter_mut().enumerate() {
        span.shared_reload = spans.shared_reload[block_index];
        span.retained_end_of_block = call_boundary
            .retained_end_of_block
            .get(block_index)
            .copied()
            .unwrap_or(false);
    }
    // A scalar ValueId belongs to its defining machine. Recreate just the
    // inline context on reloads, without duplicating work or proof obligations.
    let mut reload_provenance = selected_instructions::SelectedInstructionProvenance::default();
    if let selected_instructions::VirtualRegisterOrigin::InstructionResult { instruction, .. } =
        scanned.victim.origin
        && let Some(definition) = function.blocks[scanned.block_index].instruction(instruction)
        && let Some(owner) = definition.provenance.inlined_machine()
    {
        reload_provenance.set_inlined_machine(owner);
        reload_provenance
            .set_inlined_call_chain(definition.provenance.inlined_call_chain().to_vec());
    }
    Ok(RuntimeSpillDerivation {
        block_count: function.blocks.len(),
        use_blocks: scanned.use_blocks,
        dedicated_tie_uses: scanned.dedicated_tie_uses,
        span_closes: spans.span_closes,
        register_instruction_spans: scanned.register_instruction_spans,
        crossed_unit_write: spans.crossed_unit_write,
        has_established_store_retains,
        has_retained_end_of_block,
        retained_uses: scanned.retained_uses,
        hoisted_loop_reloads: call_boundary.hoisted_loop_reloads,
        victim: scanned.victim.clone(),
        lineage: scanned.lineage,
        reload_provenance,
        address_scalar_type: ScalarType::Integer(unsigned),
        definitions: scanned.definitions,
        self_pass_edges: scanned.self_pass_edges,
        assignment,
        structural_uses: scanned.structural_uses,
        resident_bindings: scanned.resident_bindings,
        first_instruction,
        first_register,
        address: checked.address,
        load: checked.load,
        store: checked.store,
        direct_frame_load: checked.direct_frame_load,
        direct_frame_store: checked.direct_frame_store,
        direct_float_frame: checked.direct_float_frame,
        transfer_kind: checked.transfer_kind,
        carrier_class: checked.carrier_class,
        bits_conversion: checked.bits_conversion,
        width: scanned.width,
    })
}

struct ImmediatePostDefRetentionContext<'a> {
    function: &'a selected_instructions::SelectedFunction,
    register: VirtualRegisterId,
    victim: &'a VirtualRegister,
    definitions: &'a [StorageDefinition],
    self_pass_edges: &'a [SelfPassBackEdge],
    structural_uses: &'a [StructuralArgumentUse],
    dedicated_tie_uses: &'a SparseBlockLists<(usize, u16)>,
    shared_reload: &'a [bool],
    span_closes: &'a SparseBlockLists<usize>,
}

/// Retain uses of `register` that immediately follow its definition (with zero
/// intervening instructions), plus any subsequent unpinned uses in the same
/// unbroken `shared_reload` span when the definition is unpinned. Because the
/// spill store has no clobbers and a reload at the very next instruction would
/// occupy the same single register slot back-to-back, retaining the live value
/// avoids emitting a redundant `Store64` followed immediately by `Load64Frame`
/// without increasing register pressure. Always leaves at least one remaining
/// reloaded use so the spill strictly shortens `register`'s live range; the
/// `RuntimeSpillSpanPolicy::PerUse` fallback skips this retention entirely.
fn retain_immediate_post_def_uses(
    context: &ImmediatePostDefRetentionContext<'_>,
    total_reloaded_uses: usize,
    use_positions: &mut [slot::BlockUsePositions],
    retained_uses: &mut Vec<(SelectedInstructionId, u16)>,
) {
    use register_model::RegisterOperandAccess;

    let ImmediatePostDefRetentionContext {
        function,
        register,
        victim,
        definitions,
        self_pass_edges,
        structural_uses,
        dedicated_tie_uses,
        shared_reload,
        span_closes,
    } = *context;

    let mut remaining_reloaded = total_reloaded_uses;
    if remaining_reloaded <= 1 {
        return;
    }

    let mut added_retained = RetainedUseSet::default();
    let existing_retained: &[(SelectedInstructionId, u16)] = retained_uses;

    let mut ops_buf: Vec<u16> = Vec::new();
    let mut retained_indices: Vec<usize> = Vec::new();

    let collect_retainable_ops = |block_index: usize,
                                  inst_index: usize,
                                  def_is_fixed: bool,
                                  added: &RetainedUseSet,
                                  ops: &mut Vec<u16>|
     -> Option<SelectedInstructionId> {
        ops.clear();
        let block = &function.blocks[block_index];
        let inst = block.instructions.get(inst_index)?;
        if self_pass_edges.iter().any(|edge| {
            edge.block_index == block_index && edge.removed_instructions.contains(&inst.id)
        }) {
            return None;
        }
        if structural_uses.iter().any(|pending| {
            pending.block == block_index
                && !pending.dedicated_reload
                && pending.loads.contains(&inst.id)
        }) {
            return None;
        }
        if slot::is_compiler_spill_store64(inst).is_some_and(|(val_reg, _)| val_reg == register) {
            return None;
        }
        if def_is_fixed
            && (inst
                .operands
                .iter()
                .any(|operand| operand.fixed_view.is_some() || operand.early_clobber)
                || span_closes
                    .block_slice(block_index)
                    .binary_search(&inst_index)
                    .is_ok())
        {
            return None;
        }
        let block_dedicated_ties = dedicated_tie_uses.block_slice(block_index);
        for operand in &inst.operands {
            if operand.virtual_register != register {
                continue;
            }
            if operand.access != RegisterOperandAccess::Use
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
                || block_dedicated_ties
                    .binary_search(&(inst_index, operand.operand))
                    .is_ok()
                || existing_retained
                    .binary_search(&(inst.id, operand.operand))
                    .is_ok()
                || added.contains((inst.id, operand.operand))
                || inst
                    .operands
                    .iter()
                    .any(|other| other.tied_to == Some(operand.operand))
            {
                return None;
            }
            ops.push(operand.operand);
        }
        if ops.is_empty() {
            return None;
        }
        Some(inst.id)
    };

    for definition in definitions {
        if definition.register != register {
            continue;
        }
        let block_index = definition.block_index;
        let block = &function.blocks[block_index];
        let (use_idx, def_is_fixed) = match definition.position {
            super::StoragePosition::AfterInstruction(_) => {
                let Some(def_idx) = decode_definition_anchor(definition.anchor) else {
                    continue;
                };
                let def_inst = &block.instructions[def_idx];
                let mut def_op = None;
                let mut invalid_def = false;
                for operand in &def_inst.operands {
                    if operand.virtual_register == register {
                        if operand.access != RegisterOperandAccess::Def
                            || operand.tied_to.is_some()
                            || operand.early_clobber
                        {
                            invalid_def = true;
                            break;
                        }
                        def_op = Some(operand);
                    }
                }
                let Some(def_op) = def_op else {
                    continue;
                };
                if invalid_def {
                    continue;
                }
                (def_idx + 1, def_op.fixed_view.is_some())
            }
            super::StoragePosition::BlockStart => (0, victim.entry_fixed_view.is_some()),
            super::StoragePosition::AfterUseDef { .. } => continue,
        };

        let Some(first_id) = collect_retainable_ops(
            block_index,
            use_idx,
            def_is_fixed,
            &added_retained,
            &mut ops_buf,
        ) else {
            continue;
        };
        if remaining_reloaded <= ops_buf.len() {
            continue;
        }
        retained_indices.clear();
        retained_indices.push(use_idx);
        for &operand_index in &ops_buf {
            added_retained.insert((first_id, operand_index));
            remaining_reloaded -= 1;
        }

        if !def_is_fixed && shared_reload[block_index] {
            let closes = span_closes.block_slice(block_index);
            let positions = &use_positions[block_index];
            let mut close_cursor = closes.partition_point(|&close_idx| close_idx < use_idx);
            let mut pinned_cursor = positions
                .pinned
                .partition_point(|&pinned_idx| pinned_idx <= use_idx);
            let mut dedicated_cursor = positions
                .dedicated
                .partition_point(|&dedicated_idx| dedicated_idx <= use_idx);
            let mut prev_idx = use_idx;
            for &next_idx in &positions.unpinned {
                if next_idx <= prev_idx {
                    continue;
                }
                if advance_any_in_half_open(closes, &mut close_cursor, prev_idx, next_idx) {
                    break;
                }
                if advance_any_in_open_closed(
                    &positions.pinned,
                    &mut pinned_cursor,
                    prev_idx,
                    next_idx,
                ) || advance_any_in_open_closed(
                    &positions.dedicated,
                    &mut dedicated_cursor,
                    prev_idx,
                    next_idx,
                ) {
                    break;
                }
                let Some(next_id) = collect_retainable_ops(
                    block_index,
                    next_idx,
                    false,
                    &added_retained,
                    &mut ops_buf,
                ) else {
                    break;
                };
                if remaining_reloaded <= ops_buf.len() {
                    break;
                }
                retained_indices.push(next_idx);
                for &operand_index in &ops_buf {
                    added_retained.insert((next_id, operand_index));
                    remaining_reloaded -= 1;
                }
                prev_idx = next_idx;
            }
        }
        retain_sorted_excluding(&mut use_positions[block_index].unpinned, &retained_indices);
    }

    if !added_retained.entries.is_empty() {
        retained_uses.extend_from_slice(&added_retained.entries);
        if !retained_uses.windows(2).all(|pair| pair[0] < pair[1]) {
            retained_uses.sort_unstable();
            retained_uses.dedup();
        }
    }
}

const RETAINED_USE_INLINE_LIMIT: usize = 16;
const RETAINED_USE_EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct RetainedUseSet {
    entries: Vec<(SelectedInstructionId, u16)>,
    slots: Option<Box<[u32]>>, // `None` below `RETAINED_USE_INLINE_LIMIT`; power-of-two linear-probing index once promoted.
}

impl RetainedUseSet {
    #[inline]
    fn contains(&self, key: (SelectedInstructionId, u16)) -> bool {
        let Some(slots) = &self.slots else {
            return self.entries.contains(&key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_retained_use_key(key) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == RETAINED_USE_EMPTY_SLOT {
                return false;
            }
            if self.entries[slot_value as usize] == key {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert(&mut self, key: (SelectedInstructionId, u16)) -> bool {
        if self.slots.is_none() {
            if self.entries.contains(&key) {
                return false;
            }
            if self.entries.len() < RETAINED_USE_INLINE_LIMIT {
                self.entries.push(key);
                return true;
            }
            self.rebuild_slots(64);
        } else if (self.entries.len() + 1) * 4
            >= self.slots.as_ref().map_or(0, |slots| slots.len()) * 3
        {
            let next_capacity = self.slots.as_ref().map_or(64, |slots| slots.len() * 2);
            self.rebuild_slots(next_capacity);
        }
        let slots = self
            .slots
            .as_mut()
            .expect("open-addressed retained use table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_retained_use_key(key) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == RETAINED_USE_EMPTY_SLOT {
                let entry_index = self.entries.len();
                let compact_index =
                    u32::try_from(entry_index).expect("retained use count fits in u32");
                debug_assert_ne!(compact_index, RETAINED_USE_EMPTY_SLOT);
                self.entries.push(key);
                slots[slot_position] = compact_index;
                return true;
            }
            if self.entries[slot_value as usize] == key {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut slots = vec![RETAINED_USE_EMPTY_SLOT; slot_capacity].into_boxed_slice();
        let slot_mask = slot_capacity - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let compact_index = u32::try_from(entry_index).expect("retained use count fits in u32");
            debug_assert_ne!(compact_index, RETAINED_USE_EMPTY_SLOT);
            let mut slot_position = (mix_retained_use_key(entry_key) as usize) & slot_mask;
            while slots[slot_position] != RETAINED_USE_EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = compact_index;
        }
        self.slots = Some(slots);
    }
}

#[inline]
fn mix_retained_use_key((instruction, operand): (SelectedInstructionId, u16)) -> u64 {
    let mut state = (u64::from(instruction.0) << 16) ^ u64::from(operand);
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d049bb133111eb);
    state ^ (state >> 31)
}

/// Advances `cursor` over ascending `sorted` to check whether any element lies in `[lower, upper)`.
#[inline]
fn advance_any_in_half_open(
    sorted: &[usize],
    cursor: &mut usize,
    lower: usize,
    upper: usize,
) -> bool {
    while *cursor < sorted.len() && sorted[*cursor] < lower {
        *cursor += 1;
    }
    sorted.get(*cursor).is_some_and(|&entry| entry < upper)
}

/// Advances `cursor` over ascending `sorted` to check whether any element lies in `(lower, upper]`.
#[inline]
fn advance_any_in_open_closed(
    sorted: &[usize],
    cursor: &mut usize,
    lower: usize,
    upper: usize,
) -> bool {
    while *cursor < sorted.len() && sorted[*cursor] <= lower {
        *cursor += 1;
    }
    sorted.get(*cursor).is_some_and(|&entry| entry <= upper)
}

/// Removes all elements of ascending `excluded` from ascending `values` in O(N + M) time.
fn retain_sorted_excluding(values: &mut Vec<usize>, excluded: &[usize]) {
    if excluded.is_empty() {
        return;
    }
    let mut cursor = 0;
    values.retain(|&value| {
        while cursor < excluded.len() && excluded[cursor] < value {
            cursor += 1;
        }
        excluded.get(cursor) != Some(&value)
    });
}

#[cfg(test)]
mod derivation_helper_tests {
    use super::{
        SparseBlockLists, advance_any_in_half_open, advance_any_in_open_closed,
        retain_sorted_excluding,
    };

    #[test]
    fn sparse_block_lists_preserves_empty_single_and_multi_block_slices() {
        let empty: SparseBlockLists<usize> = SparseBlockLists::empty();
        assert!(empty.is_empty());
        assert_eq!(empty.block_slice(0), &[]);

        let mut single: SparseBlockLists<usize> = SparseBlockLists::empty();
        let start = single.begin_block();
        single.push_item(4);
        single.push_item(9);
        single.finish_block(3, start);
        assert!(!single.is_empty());
        assert_eq!(single.block_slice(0), &[]);
        assert_eq!(single.block_slice(3), &[4, 9]);
        assert_eq!(single.block_slice(4), &[]);

        let mut multi: SparseBlockLists<usize> = SparseBlockLists::empty();
        let b1 = multi.begin_block();
        multi.push_item(7);
        multi.push_item(2);
        multi.push_item(7);
        multi.finish_block_sorted_dedup(1, b1);
        let b4 = multi.begin_block();
        multi.finish_block_sorted_dedup(4, b4);
        let b9 = multi.begin_block();
        multi.extend_from_slice(&[10, 5, 10, 3]);
        multi.finish_block_sorted_dedup(9, b9);
        assert_eq!(multi.block_slice(0), &[]);
        assert_eq!(multi.block_slice(1), &[2, 7]);
        assert_eq!(multi.block_slice(4), &[]);
        assert_eq!(multi.block_slice(9), &[3, 5, 10]);
        assert_eq!(multi.block_slice(12), &[]);
    }

    #[test]
    fn monotone_range_cursors_and_sorted_exclusion_match_reference_scans() {
        let closes = [2, 5, 11];
        let mut close_cursor = 0;
        assert!(!advance_any_in_half_open(&closes, &mut close_cursor, 0, 2));
        assert!(advance_any_in_half_open(&closes, &mut close_cursor, 2, 4));
        assert!(!advance_any_in_half_open(&closes, &mut close_cursor, 6, 11));
        assert!(advance_any_in_half_open(&closes, &mut close_cursor, 11, 15));

        let pinned = [1, 4, 9];
        let mut pinned_cursor = 0;
        assert!(!advance_any_in_open_closed(
            &pinned,
            &mut pinned_cursor,
            1,
            3
        ));
        assert!(advance_any_in_open_closed(
            &pinned,
            &mut pinned_cursor,
            3,
            4
        ));
        assert!(!advance_any_in_open_closed(
            &pinned,
            &mut pinned_cursor,
            4,
            8
        ));
        assert!(advance_any_in_open_closed(
            &pinned,
            &mut pinned_cursor,
            8,
            12
        ));

        let mut unpinned = vec![1, 3, 4, 7, 10, 12];
        retain_sorted_excluding(&mut unpinned, &[0, 3, 7, 12, 99]);
        assert_eq!(unpinned, vec![1, 4, 10]);
    }

    #[test]
    fn retained_use_set_promotes_and_deduplicates_keys() {
        let mut set = super::RetainedUseSet::default();
        for inst_index in (0..48u32).rev() {
            let key = (
                super::SelectedInstructionId(inst_index),
                (inst_index % 4) as u16,
            );
            assert!(!set.contains(key));
            assert!(set.insert(key));
            assert!(set.contains(key));
        }
        assert!(set.slots.is_some());
        for inst_index in [0u32, 15, 16, 31, 47] {
            let key = (
                super::SelectedInstructionId(inst_index),
                (inst_index % 4) as u16,
            );
            assert!(set.contains(key));
            assert!(!set.insert(key));
        }
        assert!(!set.contains((super::SelectedInstructionId(999), 0)));
    }
}
