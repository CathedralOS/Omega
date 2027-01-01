// Loop-invariant code motion for selected functions: hoists pure operations and non-aliased loads into unique `Jump` preheaders under per-class register pressure budgets, then delegates mutable-field promotion to `loop_scalar_promotion.rs`.

mod dominators_and_pressure;
mod loop_scalar_promotion;
mod write_and_pointer_analysis;

#[cfg(test)]
mod tests;

use dominators_and_pressure::{
    FlatBlockGraph, LoopPressureInputs, PressureScratch, compute_dominators_from_rpo,
    compute_dominators_if_cyclic, dominates, has_backedge_rpo, lookup_block_pos,
};
#[cfg(test)]
use dominators_and_pressure::{
    LivenessBitsets, LocalBlockGraph, solve_loop_pressure_liveness_worklist,
};
#[cfg(test)]
use write_and_pointer_analysis::analyze_loop_writes;
#[cfg(test)]
pub(super) use write_and_pointer_analysis::build_pointer_origins;
pub(super) use write_and_pointer_analysis::{
    LicmPtrRoot, PtrOriginInfo, PtrOriginScratch, build_pointer_origins_into,
    build_pointer_origins_with_publication_into,
};
use write_and_pointer_analysis::{
    LoopWriteScratch, LoopWriteSummary, analyze_loop_writes_with_scratch, push_unique_place,
};

use super::*;
use crate::selected_rewrites::rewrites::window_hazards::{UnrosteredReach, unrostered_reach};
use calling_conventions::ValueLocation;
use selected_instruction_analyses::allocation_legality::compute::evex_vl_eligible_registers;

use selected_instruction_analyses::AvailableFeatures;
use selected_instruction_analyses::loop_optimization::legality::LoopVectorBank;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    AlgebraicProperties, ObligationSafety, SelectedImageAddressReference,
    SelectedMemoryAccessOrigin,
};
use semantic_vocabulary::{MachineId, OperationId, PlaceId, StructuralPlaceKind};
use target::{X86FeatureSet, X86TargetFeature};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

/// Generation-stamped dense map keyed by `VirtualRegisterId`, tracking live
/// entry count for O(1) fixed-point convergence checks.
#[derive(Clone)]
pub(super) struct VregStampMap<V> {
    inner: StampMap<V>, // generation-stamped storage; avoids O(V) zeroing between loops
    len: usize,         // exact count of currently live entries for O(1) fixed-point checks
}

impl<V> VregStampMap<V> {
    fn new() -> Self {
        Self {
            inner: StampMap::new(),
            len: 0,
        }
    }

    #[inline]
    pub(super) fn get(&self, key: &VirtualRegisterId) -> Option<&V> {
        self.inner.get(key.0)
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: V) {
        if self.inner.insert(key.0, value).is_none() {
            self.len += 1;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn clear(&mut self) {
        self.inner.clear();
        self.len = 0;
    }
}

impl<V> Default for VregStampMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

/// Zero-copy overlay of loop-local pointer origins over the function-wide map,
/// avoiding O(max_vreg) dense `VregStampMap::clone` copies per loop.
#[derive(Clone, Copy)]
pub(super) struct LoopPtrOrigins<'a> {
    base: &'a VregStampMap<(LicmPtrRoot, u32)>,
    extra: Option<&'a VregStampMap<(LicmPtrRoot, u32)>>,
}

impl<'a> LoopPtrOrigins<'a> {
    #[inline]
    pub(super) const fn base_only(base: &'a VregStampMap<(LicmPtrRoot, u32)>) -> Self {
        Self { base, extra: None }
    }

    #[inline]
    pub(super) const fn with_overlay(
        base: &'a VregStampMap<(LicmPtrRoot, u32)>,
        extra: &'a VregStampMap<(LicmPtrRoot, u32)>,
    ) -> Self {
        Self {
            base,
            extra: Some(extra),
        }
    }

    #[inline]
    pub(super) fn get(&self, key: &VirtualRegisterId) -> Option<&(LicmPtrRoot, u32)> {
        if let Some(extra) = self.extra
            && let Some(value) = extra.get(key)
        {
            return Some(value);
        }
        self.base.get(key)
    }
}

/// Compact sorted set for small local/incoming slot sets (typically 0..8 items).
pub(super) type SmallSet<T> = FlatSet<T>;

/// Compact sorted map for tiny per-loop CSE tables (capped at 8..16 entries).
type SmallMap<K, V> = FlatMap<K, V>;

const MAX_HOISTED_PER_LOOP: usize = 16;
const MAX_HOISTED_VEC_LOADS_PER_LOOP: usize = 16;
const MAX_HOISTED_SCALAR_LOADS_AARCH64: usize = 8;
const MAX_HOISTED_SCALAR_LOADS_X86_64: usize = 6;
const VEC_PRESSURE_RESERVE_TWO_ADDRESS: usize = 4;
const VEC_PRESSURE_RESERVE_THREE_ADDRESS: usize = 3;
// Physical reservations are already excluded. Keep up to six temporaries
// for addressing, tied operands and edge copies, capped at a third of the
// usable bank so small banks still have room for invariant values.
fn gpr_pressure_reserve(capacity: usize) -> usize {
    (capacity / 3).min(6)
}
const CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE: usize = 2;

fn scalar_load_info(kind: &SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-load recognizer for LICM; non-scalar-load kinds return None.
    match kind {
        SelectedInstructionKind::Load64 { byte_offset } => Some((*byte_offset, 8)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((*byte_offset, 4)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((*byte_offset, 2)),
        SelectedInstructionKind::Load8 { byte_offset } => Some((*byte_offset, 1)),
        _ => None,
    }
}

fn inst_blocks_provenance_transfer_to_terminator(
    instruction: &SelectedInstruction,
    features: AvailableFeatures,
) -> bool {
    instruction.kind.is_call_or_barrier()
        || instruction.kind.effect().may_trap
        || (instruction.provenance.has_any_obligations()
            && !can_move_pure_register(instruction, features))
}

fn is_guaranteed_local_provenance_host(
    instruction: &SelectedInstruction,
    features: AvailableFeatures,
) -> bool {
    !inst_blocks_provenance_transfer_to_terminator(instruction, features)
        && !instruction.provenance.has_any_obligations()
        && !matches!(
            instruction.kind,
            SelectedInstructionKind::ImageAddress { .. }
        )
        && instruction.provenance.work_settles_only_claimed_sites()
        && !can_move_pure_register(instruction, features)
        && packed_vec_load_info(&instruction.kind, features.x86_features()).is_none()
        && scalar_load_info(&instruction.kind).is_none()
}

/// Computes, for each instruction in `block` before `last_barrier_idx`, whether a
/// guaranteed surviving non-barrier, non-obligation, non-hoistable host instruction
/// exists strictly before the next barrier so pure work provenance can stay local
/// without ever crossing or attaching to a barrier or obligation instruction.
fn compute_pre_barrier_local_host_slots(
    block: &SelectedBlock,
    features: AvailableFeatures,
    slots: &mut Vec<bool>,
) {
    let instruction_count = block.instructions.len();
    slots.clear();
    slots.resize(instruction_count, false);
    let mut has_local_host_before_barrier = false;
    for instruction_index in (0..instruction_count).rev() {
        let instruction = &block.instructions[instruction_index];
        if inst_blocks_provenance_transfer_to_terminator(instruction, features) {
            slots[instruction_index] = false;
            has_local_host_before_barrier = false;
        } else if is_guaranteed_local_provenance_host(instruction, features) {
            slots[instruction_index] = has_local_host_before_barrier;
            has_local_host_before_barrier = true;
        } else {
            slots[instruction_index] = has_local_host_before_barrier;
        }
    }
}

fn can_transfer_block_provenance_to_terminator(terminator: &SelectedTerminator) -> bool {
    !matches!(
        terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::EliminateEmpty { .. }
    ) && !terminator_successors(terminator)
        .iter()
        .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }))
}

/// An accepted fact belongs to one local or inlined operation. Moving
/// unrelated obligations along with that fact would bypass their guards.
pub(super) fn owns_only_obligation(
    instruction: &SelectedInstruction,
    obligation: semantic_vocabulary::ObligationId,
) -> bool {
    match (
        instruction.provenance.obligations_slice(),
        instruction.provenance.inlined_obligations(),
    ) {
        ([local], []) => *local == obligation,
        ([], [(machine, source)]) => {
            *source == obligation && instruction.provenance.inlined_machine() == Some(*machine)
        }
        _ => false,
    }
}

/// Query the preheader's proofs. An instruction selected under a feature
/// probe in the loop body may lose that proof when it moves.
fn preheader_supports(properties: AlgebraicProperties, features: AvailableFeatures) -> bool {
    match features {
        AvailableFeatures::X86_64(available) => {
            crate::aegraph::admission::x86_supports(properties, available)
        }
        AvailableFeatures::Aarch64(available) => properties
            .required_aarch64_feature
            .is_none_or(|required| available.contains(required)),
        AvailableFeatures::None => {
            properties.required_x86_feature.is_none()
                && properties.required_aarch64_feature.is_none()
        }
    }
}

fn can_move_pure_register(instruction: &SelectedInstruction, features: AvailableFeatures) -> bool {
    use SelectedInstructionKind as Kind;
    let properties = instruction.kind.algebraic_properties();
    if !properties.is_pure_value_op || !preheader_supports(properties, features) {
        return false;
    }
    match properties.obligation_safety {
        ObligationSafety::AlwaysTotal => {
            if let Kind::PackedBroadcastGpr512 { lane_bytes } = instruction.kind
                && !matches!(lane_bytes, 1 | 2 | 4 | 8)
            {
                return false;
            }
            !instruction.provenance.has_any_obligations()
                || if_convert::is_unconditionally_total_imm_shift(&instruction.kind)
        }
        // These lower to nontrapping word arithmetic. Only the computation
        // moves. Its accepted fact stays attached to the kind, its obligation
        // stays on the original path, and speculative results lose range facts.
        ObligationSafety::ExactIntArithmetic { .. } => {
            let (Kind::ExactAddI64 { obligation, .. }
            | Kind::ExactSubtractI64 { obligation, .. }
            | Kind::ExactMultiplyI64 { obligation, .. }
            | Kind::ExactAddI64Immediate { obligation, .. }
            | Kind::ExactSubtractI64Immediate { obligation, .. }
            | Kind::ExactMultiplyI64Immediate { obligation, .. }) = instruction.kind
            else {
                return false;
            };
            owns_only_obligation(instruction, obligation)
        }
        // LICM has no preheader range proof for the count, exact shift
        // result or divisor. Loads go through separate alias analysis.
        ObligationSafety::ShiftCountBelowWidth { .. }
        | ObligationSafety::DivisionByNonZero
        | ObligationSafety::MemoryOrBarrier => false,
    }
}

pub(super) fn is_obligation_read_role(role: &SelectedMemoryAccessRole) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
    )
}

/// Collects all `PlaceId`s whose declared structural type is a borrowed view
/// descriptor (`@[T]` / `@mutable [T]`, i.e., a 16-byte `(ptr, len)` header
/// whose backing elements live in a separate buffer).
pub(super) fn collect_borrowed_view_places_into(
    function: &SelectedFunction,
    places: &mut Vec<PlaceId>,
    borrowed_types: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) {
    places.clear();
    borrowed_types.clear();
    let Some(structural) = function.structural.as_ref() else {
        return;
    };
    for declaration in &structural.structural_types {
        if matches!(
            declaration.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                | StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                }
        ) {
            borrowed_types.push(declaration.id);
        }
    }
    if borrowed_types.is_empty() {
        return;
    }
    if !borrowed_types.is_sorted() {
        borrowed_types.sort_unstable();
    }
    borrowed_types.dedup();
    let is_borrowed_descriptor_type = |ty_id| borrowed_types.binary_search(&ty_id).is_ok();

    for parameter in structural.parameters.iter() {
        if is_borrowed_descriptor_type(parameter.semantic.structural_type) {
            push_unique_place(places, parameter.semantic.place);
        }
    }
    for (_, parameters) in &function.structural_block_parameters {
        for parameter in parameters.iter() {
            if is_borrowed_descriptor_type(parameter.structural_type) {
                push_unique_place(places, parameter.place);
            }
        }
    }
    for declaration in structural.structural_places.iter() {
        match declaration.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } if is_borrowed_descriptor_type(structural_type) => {
                push_unique_place(places, declaration.id);
            }
            StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::Result => {}
        }
    }
    if !places.is_sorted() {
        places.sort_unstable();
    }
}

// Two forms can read the same bytes but produce different lane layouts.
// All admitted forms have only a byte offset, folded into the root-relative key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PackedLoadForm {
    Load512,
    BroadcastLoad64To256,
    BroadcastLoad128To256,
    Load256,
    Load128,
    Load64ZeroExtend,
    Load32ZeroExtend,
}

type PackedLoadKey = (LicmPtrRoot, u32, PackedLoadForm);

fn packed_vec_load_info(
    kind: &SelectedInstructionKind,
    features: X86FeatureSet,
) -> Option<(u32, u32, PackedLoadForm)> {
    use SelectedInstructionKind as Kind;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Admit only single-result loads with a known preheader encoding.
    let form = match kind {
        Kind::PackedLoad512 { .. } if features.contains(X86TargetFeature::Avx512f) => {
            PackedLoadForm::Load512
        }
        Kind::PackedBroadcastLoad64To256 { .. } if features.contains(X86TargetFeature::Avx2) => {
            PackedLoadForm::BroadcastLoad64To256
        }
        Kind::PackedBroadcastLoad128To256 { .. } if features.contains(X86TargetFeature::Avx2) => {
            PackedLoadForm::BroadcastLoad128To256
        }
        Kind::PackedLoad256 { .. } => PackedLoadForm::Load256,
        Kind::PackedLoad128 { .. } => PackedLoadForm::Load128,
        Kind::PackedLoad64ZeroExtend { .. } => PackedLoadForm::Load64ZeroExtend,
        Kind::PackedLoad32ZeroExtend { .. } => PackedLoadForm::Load32ZeroExtend,
        _ => return None,
    };
    let (false, offset, width) = kind.pointer_access()? else {
        return None;
    };
    Some((offset, u32::try_from(width).ok()?, form))
}

/// A shift at the start of a header can move across its unconditional
/// incoming jump when the jump ignores the clobbered flags and a compare
/// replaces all of them before the first use. Never move an implicit def.
fn movable_header_shift(
    instructions: &[SelectedInstruction],
    jump: &SelectedInstruction,
) -> Option<SelectedInstructionId> {
    let (shift, following) = instructions.split_first()?;
    if !if_convert::is_unconditionally_total_imm_shift(&shift.kind)
        || shift.clobbers.is_empty()
        || !matches!(jump.kind, SelectedInstructionKind::Jump)
    {
        return None;
    }
    let reads_flags = |instruction: &SelectedInstruction| {
        instruction
            .implicit_uses
            .iter()
            .any(|unit| shift.clobbers.contains(unit))
    };
    if reads_flags(jump) {
        return None;
    }
    for instruction in following {
        if reads_flags(instruction) {
            return None;
        }
        if matches!(
            instruction.kind,
            SelectedInstructionKind::CompareI64
                | SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate { .. }
        ) && shift
            .clobbers
            .iter()
            .all(|unit| instruction.implicit_defs.contains(unit))
        {
            return Some(shift.id);
        }
    }
    None
}

#[cfg(test)]
pub(super) fn hoist_loop_invariants(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    hoist_invariants_for_machine(
        &FunctionMachineContext::baseline(function, environment),
        function,
        environment,
        vec128_class,
        slot_size_of,
        is_multi_def,
        LicmHoistOptions::default(),
    ) == HoistOutcome::Changed
}

/// Stage 06 Loop-Invariant Code Motion (LICM):
/// Hoists pure register computations supported in the preheader,
/// and loop-invariant 4-, 8-, 16-, 32- and 64-byte vector
/// loads from provably immutable or non-aliased storage out of call-free
/// natural loops into their unique `Jump` preheader, with CSE and a
/// target-aware vector register pressure cap.
/// Preserves `blocks_and_calls_unchanged` and exact `provenance` accounting.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HoistOutcome {
    Acyclic,
    Unchanged,
    Changed,
}

#[derive(Default)]
pub(super) struct LicmScratch {
    dominator_scratch: dominators_and_pressure::DominatorScratch,
    in_loop: StampSet,
    members: ScratchArena<usize>,
    loops: ScratchArena<(usize, usize, usize)>,
    membership: ScratchArena<bool>,
    succ_offsets: ScratchArena<usize>,
    succ_targets: ScratchArena<usize>,
    pred_offsets: ScratchArena<usize>,
    pred_targets: ScratchArena<usize>,
    pred_counts: ScratchArena<usize>,
    rpo: ScratchArena<usize>,
    rpo_pos: ScratchArena<usize>,
    worklist: ScratchArena<usize>,
    block_param_counts: ScratchArena<usize>,
    block_param_offsets: ScratchArena<usize>,
    view_places: ScratchArena<PlaceId>,
    block_param_vregs: ScratchArena<VirtualRegisterId>,
    param_block_list: ScratchArena<(VirtualRegisterId, usize)>,
    borrowed_types: ScratchArena<semantic_vocabulary::StructuralTypeId>,
    invariant_header_param_list: ScratchArena<(VirtualRegisterId, VirtualRegisterId)>,
    invariant_param_candidates: ScratchArena<(VirtualRegisterId, VirtualRegisterId)>,
    local_transfer_slots_buf: ScratchArena<bool>,
    ephemeral_transfer_uses: ScratchArena<VirtualRegisterId>,
    loop_ptr_edges: ScratchArena<(VirtualRegisterId, VirtualRegisterId, Option<u32>)>,

    block_index_by_id: StampMap<usize>,
    pressure_scratch: PressureScratch,
    def_counts: StampMap<usize>,
    origins: selected_instructions::compaction::OriginInstructionIndex,
    term_used_vregs: StampSet,
    reg_class_map: StampMap<RegisterClassId>,
    vec_vregs: StampMap<usize>,
    gpr_vregs: StampMap<usize>,
    param_block_map: StampMap<usize>,
    protected_same_home_vregs: StampSet,
    obligation_read_insts: StampSet,
    ptr_info: PtrOriginInfo,
    ptr_origin_scratch: PtrOriginScratch,
    loop_ptr_overlay: VregStampMap<(LicmPtrRoot, u32)>,
    write_scratch: LoopWriteScratch,
    loop_defs: StampMap<()>,
    invariant_header_params: StampMap<VirtualRegisterId>,
    cse_remap: StampMap<VirtualRegisterId>,
    speculated_definitions: StampSet,
    has_speculated: bool,
    hoisted_mem_insts: StampSet,
    deleted_mem_insts: StampSet,
    non_ephemeral_gprs: StampSet,
    settled_blocks: StampSet,
    scalar_promo: loop_scalar_promotion::ScalarPromotionScratch,
    has_initial_hoist_tables: bool,
    num_gpr_vregs: usize,
}

impl LicmScratch {
    /// Query original IDs before compacting after a successful hoist.
    pub(super) fn invalidated(&self, register: VirtualRegisterId) -> bool {
        self.speculated_definitions.contains(register.0)
    }

    #[inline]
    pub(super) fn has_invalidated(&self) -> bool {
        self.has_speculated
    }
}

/// Optional publication facts and reusable scratch workspace for
/// [`hoist_invariants_for_machine`].
#[derive(Default)]
pub(super) struct LicmHoistOptions<'a> {
    pub(super) publication: Option<&'a target_vocabulary::NativePublicationFacts>,
    pub(super) scratch: Option<&'a mut LicmScratch>,
}

pub(in crate::selected_rewrites::vector_promotion::licm) struct InitialLoopCfg<'a> {
    pub(in crate::selected_rewrites::vector_promotion::licm) blocks_sorted: bool,
    pub(in crate::selected_rewrites::vector_promotion::licm) entry_idx: usize,
    pub(in crate::selected_rewrites::vector_promotion::licm) succs: FlatBlockGraph<'a>,
    pub(in crate::selected_rewrites::vector_promotion::licm) preds: FlatBlockGraph<'a>,
    pub(in crate::selected_rewrites::vector_promotion::licm) doms:
        dominators_and_pressure::Dominators,
}

#[derive(Clone, Copy)]
struct HoistInputs<'a> {
    environment: &'a ValidatedTargetRegisterEnvironment,
    publication: Option<&'a target_vocabulary::NativePublicationFacts>,
    vec128_class: RegisterClassId,
    motion: Motion,
    machine: &'a FunctionMachineContext,
}

type InitialHoistCfgData = (bool, usize, dominators_and_pressure::Dominators);

pub(super) fn hoist_invariants_for_machine(
    machine: &FunctionMachineContext,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    options: LicmHoistOptions<'_>,
) -> HoistOutcome {
    let mut local_scratch;
    let scratch = match options.scratch {
        Some(scratch) => scratch,
        None => {
            local_scratch = LicmScratch::default();
            &mut local_scratch
        }
    };
    let publication = options.publication;
    let (outcome, initial_dom_cfg) = hoist_invariants_outcome(
        function,
        HoistInputs {
            environment,
            publication,
            vec128_class,
            motion: Motion::Full,
            machine,
        },
        &slot_size_of,
        &is_multi_def,
        scratch,
    );
    if outcome == HoistOutcome::Acyclic {
        return HoistOutcome::Acyclic;
    }
    let hoisted = outcome == HoistOutcome::Changed;
    let mut initial_cfg = initial_dom_cfg.map(|(blocks_sorted, entry_idx, doms)| InitialLoopCfg {
        blocks_sorted,
        entry_idx,
        succs: FlatBlockGraph {
            offsets: scratch.succ_offsets.as_slice(),
            targets: scratch.succ_targets.as_slice(),
        },
        preds: FlatBlockGraph {
            offsets: scratch.pred_offsets.as_slice(),
            targets: scratch.pred_targets.as_slice(),
        },
        doms,
    });
    let share_initial = !hoisted && scratch.has_initial_hoist_tables;
    let promoted = loop_scalar_promotion::promote_loop_scalar_fields(
        function,
        loop_scalar_promotion::ScalarPromotionInputs {
            allocatable_gprs: usize::from(machine.gpr_capacity()),
            environment,
            initial_block_index_by_id: &scratch.block_index_by_id,
            initial_ptr_info: share_initial.then_some(&scratch.ptr_info),
            initial_view_places: share_initial.then_some(scratch.view_places.as_slice()),
            initial_gpr_vregs: share_initial.then_some((&scratch.gpr_vregs, scratch.num_gpr_vregs)),
            initial_block_params_csr: share_initial.then_some((
                scratch.block_param_offsets.as_slice(),
                scratch.block_param_vregs.as_slice(),
            )),
            initial_loops: Some((scratch.loops.as_slice(), scratch.members.as_slice())),
        },
        &slot_size_of,
        &is_multi_def,
        &mut initial_cfg,
        &mut scratch.pressure_scratch,
        &mut scratch.write_scratch,
        &mut scratch.scalar_promo,
    );
    if hoisted || promoted {
        HoistOutcome::Changed
    } else {
        HoistOutcome::Unchanged
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Motion {
    Full,
    ScalarBits,
}

/// Baseline scalar normalization may move total shifts and extensions.
/// Keep load motion and packed transformations in the opt-in pass.
pub(super) fn hoist_scalar_bits(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    ranges: Option<&mut SelectedValueRanges>,
) -> bool {
    if function.blocks.len() < 2
        || !function.blocks.iter().any(|block| {
            block.instructions.first().is_some_and(|instruction| {
                if_convert::is_unconditionally_total_imm_shift(&instruction.kind)
            })
        })
    {
        return false;
    }
    let Some(vector_class) = environment
        .selected_keys()
        .packed_add_i16x8_reg
        .and_then(|key| environment.constraint(key))
        .and_then(|row| row.operands.get(2))
        .map(|operand| operand.class)
    else {
        return false;
    };
    let mut scratch = LicmScratch::default();
    let machine = FunctionMachineContext::baseline(function, environment);
    let (outcome, _) = hoist_invariants_outcome(
        function,
        HoistInputs {
            environment,
            publication: None,
            vec128_class: vector_class,
            motion: Motion::ScalarBits,
            machine: &machine,
        },
        |_| 0,
        is_multi_def,
        &mut scratch,
    );
    if outcome == HoistOutcome::Changed
        && let Some(ranges) = ranges
    {
        ranges.remap_registers(|old| (!scratch.invalidated(old)).then_some(old));
    }
    outcome == HoistOutcome::Changed
}

fn hoist_invariants_outcome(
    function: &mut SelectedFunction,
    inputs: HoistInputs<'_>,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut LicmScratch,
) -> (HoistOutcome, Option<InitialHoistCfgData>) {
    scratch.speculated_definitions.clear();
    scratch.has_speculated = false;
    scratch.has_initial_hoist_tables = false;
    let HoistInputs {
        environment,
        publication,
        vec128_class,
        motion,
        machine,
    } = inputs;
    let num_blocks = function.blocks.len();
    if num_blocks < 2 {
        return (HoistOutcome::Acyclic, None);
    }

    let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
    scratch.block_index_by_id.clear();
    if !blocks_sorted {
        scratch.block_index_by_id.prepare_len(num_blocks);
        for (block_index, block) in function.blocks.iter().enumerate() {
            scratch.block_index_by_id.insert(block.id.0, block_index);
        }
    }
    let Some(entry_idx) = lookup_block_pos(
        &function.blocks,
        blocks_sorted,
        &scratch.block_index_by_id,
        function.entry_block,
    ) else {
        return (HoistOutcome::Acyclic, None);
    };

    // Build flat CSR successor graph and run the RPO DAG check
    // before building predecessor arrays or allocating dominator tables.
    let succ_offsets = scratch.succ_offsets.reset();
    succ_offsets.reserve(num_blocks + 1);
    let succ_targets = scratch.succ_targets.reset();
    for block in &function.blocks {
        succ_offsets.push(succ_targets.len());
        for succ in terminator_successors(&block.terminator) {
            if let Some(v) = lookup_block_pos(
                &function.blocks,
                blocks_sorted,
                &scratch.block_index_by_id,
                succ.block,
            ) {
                succ_targets.push(v);
            }
        }
    }
    succ_offsets.push(succ_targets.len());
    let succs = FlatBlockGraph {
        offsets: succ_offsets,
        targets: succ_targets,
    };
    let rpo = scratch.rpo.reset();
    let rpo_pos = scratch.rpo_pos.reset();
    let is_cyclic = has_backedge_rpo(
        num_blocks,
        entry_idx,
        &succs,
        rpo,
        rpo_pos,
        &mut scratch.dominator_scratch,
    );
    if !is_cyclic {
        return (HoistOutcome::Acyclic, None);
    }

    let pred_counts = scratch.pred_counts.filled(num_blocks, 0usize);
    for &v in succs.targets {
        pred_counts[v] += 1;
    }
    let pred_offsets = scratch.pred_offsets.reset();
    pred_offsets.reserve(num_blocks + 1);
    let mut total_preds = 0usize;
    for &count in pred_counts.iter() {
        pred_offsets.push(total_preds);
        total_preds += count;
    }
    pred_offsets.push(total_preds);
    let pred_targets = scratch.pred_targets.filled(total_preds, 0usize);
    pred_counts.copy_from_slice(&pred_offsets[..num_blocks]);
    for u in 0..num_blocks {
        for &v in succs.neighbors(u) {
            let slot = pred_counts[v];
            pred_targets[slot] = u;
            pred_counts[v] = slot + 1;
        }
    }
    let preds = FlatBlockGraph {
        offsets: pred_offsets,
        targets: pred_targets,
    };

    let Some(doms) = compute_dominators_from_rpo(
        num_blocks,
        entry_idx,
        &preds,
        rpo,
        rpo_pos,
        &mut scratch.dominator_scratch,
    ) else {
        return (HoistOutcome::Acyclic, None);
    };
    let block_index_by_id = &scratch.block_index_by_id;

    let view_places = scratch.view_places.reset();
    let block_param_offsets = scratch.block_param_offsets.reset();
    let block_param_vregs = scratch.block_param_vregs.reset();
    let worklist = scratch.worklist.reset();
    let in_loop_mark = &mut scratch.in_loop;
    // Store each sorted member list once. Only the loop being processed
    // needs a dense membership table.
    let members = scratch.members.reset();
    let loops_by_header = scratch.loops.reset();
    for h in 0..num_blocks {
        if !doms.is_reachable(h) {
            continue;
        }
        worklist.clear();
        for &p in preds.neighbors(h) {
            if dominates(&doms, h, p) {
                worklist.push(p);
            }
        }
        if worklist.is_empty() {
            continue;
        }
        in_loop_mark.clear();
        in_loop_mark.insert(h as u32);
        let start = members.len();
        members.push(h);
        while let Some(block) = worklist.pop() {
            if in_loop_mark.insert(block as u32) {
                members.push(block);
                for &predecessor in preds.neighbors(block) {
                    if !in_loop_mark.contains(predecessor as u32) {
                        worklist.push(predecessor);
                    }
                }
            }
        }
        let ordered = &mut members[start..];
        if !ordered.is_sorted() {
            ordered.sort_unstable();
        }
        loops_by_header.push((ordered.len(), h, start));
    }
    if loops_by_header.is_empty() {
        return (HoistOutcome::Acyclic, None);
    }
    // Unique headers break ties, preserving innermost-first traversal.
    if !loops_by_header.is_sorted() {
        loops_by_header.sort_unstable();
    }

    // Pre-check whether at least one discovered loop has a unique Jump preheader
    // and contains no calls before paying for function-wide origin, pointer, and
    // register-class table builds.
    let has_settlements =
        cleanup::collect_settled_blocks_into(function, &mut scratch.settled_blocks);
    let settled_blocks = &scratch.settled_blocks;
    let has_hoist_eligible_loop = {
        let membership = scratch.membership.filled(num_blocks, false);
        let mut previous = &members[0..0];
        let mut any_eligible = false;
        for &(count, header, start) in loops_by_header.iter() {
            for &block in previous {
                membership[block] = false;
            }
            let ordered_blocks = &members[start..start + count];
            for &block in ordered_blocks {
                membership[block] = true;
            }
            previous = ordered_blocks;
            let mut outside_pred = None;
            let mut outside_count = 0usize;
            for &p in preds.neighbors(header) {
                if !membership[p] {
                    outside_pred = Some(p);
                    outside_count += 1;
                    if outside_count > 1 {
                        break;
                    }
                }
            }
            if outside_count != 1 {
                continue;
            }
            let preheader = outside_pred.expect("checked count == 1 above");
            if succs.neighbors(preheader).len() != 1
                || !matches!(
                    function.blocks[preheader].terminator,
                    SelectedTerminator::Jump { .. }
                )
                || (has_settlements && settled_blocks.contains(function.blocks[preheader].id.0))
            {
                continue;
            }
            let has_call = ordered_blocks.iter().any(|&b| {
                block_instructions(&function.blocks[b]).any(|inst| is_call_like_inst(&inst.kind))
            });
            if !has_call {
                any_eligible = true;
                break;
            }
        }
        any_eligible
    };
    if !has_hoist_eligible_loop {
        return (
            HoistOutcome::Unchanged,
            Some((blocks_sorted, entry_idx, doms)),
        );
    }
    scratch.has_initial_hoist_tables = true;

    // Track single-def virtual registers across the entire function.
    let def_counts = &mut scratch.def_counts;
    def_counts.clear();
    def_counts.prepare_len(function.virtual_registers.len());
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            *def_counts.get_or_insert_with(reg.id.0, || 0) += 1;
        }
    }
    let term_used_vregs = &mut scratch.term_used_vregs;
    term_used_vregs.clear();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            term_used_vregs.insert(register.0);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            term_used_vregs.insert(register.0);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = super::strength_reduce::spill_register_of_memory_access(access.role)
        {
            term_used_vregs.insert(register.0);
        }
    }
    use selected_instructions::compaction::RegisterReference;
    let origin_index = &mut scratch.origins;
    origin_index.rebuild_with(function, |register, reference| {
        let defines = match reference {
            RegisterReference::Instruction(access) => access.writes(),
            RegisterReference::Terminator(access) => {
                term_used_vregs.insert(register.0);
                access.writes()
            }
            RegisterReference::Edge(EdgeRegister::Parameter | EdgeRegister::CaseParameter) => true,
            RegisterReference::Edge(EdgeRegister::Structural) => {
                term_used_vregs.insert(register.0);
                false
            }
            RegisterReference::Edge(EdgeRegister::Argument | EdgeRegister::Case) => false,
        };
        if defines {
            *def_counts.get_or_insert_with(register.0, || 0) += 1;
        }
    });
    let reg_class_map = &mut scratch.reg_class_map;
    reg_class_map.clear();
    reg_class_map.prepare_len(function.virtual_registers.len());
    let gpr64_class = environment
        .constraint(environment.selected_keys().copy_i64)
        .and_then(|row| row.operands.first().map(|o| o.class));
    // XMM, YMM and ZMM views overlap. Count all live packed values against
    // the same budget, including wider temporaries that cannot move.
    let keys = environment.selected_keys();
    let load_class = |key: Option<RegisterConstraintKey>| {
        environment
            .constraint(key?)?
            .operands
            .get(1)
            .map(|operand| operand.class)
    };
    let vector_classes = [
        Some(vec128_class),
        load_class(keys.packed_load_256),
        load_class(keys.packed_load_512),
    ];
    let vec_vregs = &mut scratch.vec_vregs;
    vec_vregs.clear();
    let mut num_vec_vregs = 0usize;
    let gpr_vregs = &mut scratch.gpr_vregs;
    gpr_vregs.clear();
    let mut num_gpr_vregs = 0usize;
    let param_block_list = scratch.param_block_list.reset();
    let param_block_map = &mut scratch.param_block_map;
    param_block_map.clear();
    let block_param_counts = scratch.block_param_counts.filled(num_blocks, 0usize);
    for r in &function.virtual_registers {
        reg_class_map.insert(r.id.0, r.class);
        if vector_classes.contains(&Some(r.class)) && !vec_vregs.contains_key(r.id.0) {
            vec_vregs.insert(r.id.0, num_vec_vregs);
            num_vec_vregs += 1;
        }
        if gpr64_class == Some(r.class) && !gpr_vregs.contains_key(r.id.0) {
            gpr_vregs.insert(r.id.0, num_gpr_vregs);
            num_gpr_vregs += 1;
        }
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(b_idx) =
                lookup_block_pos(&function.blocks, blocks_sorted, block_index_by_id, block)
        {
            param_block_list.push((r.id, b_idx));
            param_block_map.insert(r.id.0, b_idx);
            block_param_counts[b_idx] += 1;
        }
    }
    block_param_offsets.clear();
    block_param_offsets.reserve(num_blocks + 1);
    let mut param_total = 0usize;
    for &count in block_param_counts.iter() {
        block_param_offsets.push(param_total);
        param_total += count;
    }
    block_param_offsets.push(param_total);
    block_param_vregs.clear();
    block_param_vregs.resize(param_total, VirtualRegisterId(0));
    block_param_counts.copy_from_slice(&block_param_offsets[..num_blocks]);
    for &(vreg, b_idx) in param_block_list.iter() {
        let cursor = block_param_counts[b_idx];
        block_param_vregs[cursor] = vreg;
        block_param_counts[b_idx] = cursor + 1;
    }
    let block_params_csr = Some((block_param_offsets.as_slice(), block_param_vregs.as_slice()));

    // Stage 07 assigns every edge-transfer argument/parameter and every tied pair
    // into one `SameHomeComponent` and rejects if any two members interfere.
    // Never hoist an instruction whose defined register belongs to a
    // `SameHomeComponent`, because hoisting extends its live range across the
    // loop and can make it overlap its target block parameter or tied partner.
    let protected_same_home_vregs = &mut scratch.protected_same_home_vregs;
    protected_same_home_vregs.clear();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if let Some(tied_op) = op.tied_to {
                    protected_same_home_vregs.insert(op.virtual_register.0);
                    if let Some(used_op) = inst.operand(tied_op) {
                        protected_same_home_vregs.insert(used_op.virtual_register.0);
                    }
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument
                        | EdgeRegister::Parameter
                        | EdgeRegister::Case
                        | EdgeRegister::CaseParameter
                ) {
                    protected_same_home_vregs.insert(register.0);
                }
            });
        }
    }

    // Memory reads carrying obligation evidence must not be dropped or speculatively hoisted.
    let obligation_read_insts = &mut scratch.obligation_read_insts;
    obligation_read_insts.clear();
    for access in &function.memory_accesses {
        if is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
    }

    let borrowed_types = scratch.borrowed_types.reset();
    collect_borrowed_view_places_into(function, view_places, borrowed_types);
    let ptr_info = &mut scratch.ptr_info;
    build_pointer_origins_with_publication_into(
        function,
        publication,
        &is_multi_def,
        ptr_info,
        &mut scratch.ptr_origin_scratch,
    );
    // A guard inside the loop cannot justify executing a ZMM load in its preheader.
    let eligible_short = if num_vec_vregs != 0
        && function.blocks.iter().any(|block| {
            machine
                .x86_features_at_block(block.id)
                .contains(X86TargetFeature::Avx512vl)
        }) {
        evex_vl_eligible_registers(function, |block| machine.x86_features_at_block(block))
    } else {
        Vec::new()
    };
    let allocatable_gprs = usize::from(machine.gpr_capacity());

    #[derive(Clone, Copy)]
    struct EphemeralVecTransferUses {
        start: u32,
        len: u16,
    }

    impl EphemeralVecTransferUses {
        fn push_from_operands(
            pool: &mut Vec<VirtualRegisterId>,
            operands: &[SelectedOperand],
        ) -> Self {
            let start = pool.len();
            for op in operands {
                if op.access == RegisterOperandAccess::Use {
                    pool.push(op.virtual_register);
                }
            }
            Self {
                start: start as u32,
                len: (pool.len() - start) as u16,
            }
        }

        #[inline]
        fn as_slice(self, pool: &[VirtualRegisterId]) -> &[VirtualRegisterId] {
            let start = self.start as usize;
            &pool[start..start + usize::from(self.len)]
        }
    }

    enum EphemeralVecConsumer {
        VecLoad {
            cse_key: PackedLoadKey,
        },
        VecTransfer {
            other_uses: EphemeralVecTransferUses,
        },
    }

    scratch.num_gpr_vregs = num_gpr_vregs;
    let mut total_changed = false;
    let write_scratch = &mut scratch.write_scratch;
    let loop_defs = &mut scratch.loop_defs;
    let invariant_header_params = &mut scratch.invariant_header_params;
    let invariant_header_param_list = scratch.invariant_header_param_list.reset();
    let invariant_param_candidates = scratch.invariant_param_candidates.reset();
    let cse_remap = &mut scratch.cse_remap;
    let hoisted_mem_insts = &mut scratch.hoisted_mem_insts;
    let deleted_mem_insts = &mut scratch.deleted_mem_insts;
    let non_ephemeral_gprs = &mut scratch.non_ephemeral_gprs;
    let local_transfer_slots_buf = scratch.local_transfer_slots_buf.reset();
    let local_transfer_slots = local_transfer_slots_buf;
    let pressure_scratch = &mut scratch.pressure_scratch;
    let mut ephemeral_vec_consumers: StampMap<Vec<EphemeralVecConsumer>> = StampMap::new();
    let ephemeral_transfer_uses = scratch.ephemeral_transfer_uses.reset();

    let membership = scratch.membership.filled(num_blocks, false);
    let mut previous = &members[0..0];
    for &(count, header, start) in loops_by_header.iter() {
        for &block in previous {
            membership[block] = false;
        }
        let ordered_blocks = &members[start..start + count];
        for &block in ordered_blocks {
            membership[block] = true;
        }
        previous = ordered_blocks;
        let in_loop = &*membership;
        // Require a unique non-loop predecessor `preheader` that unconditionally jumps to `header`.
        let mut outside_pred = None;
        let mut outside_count = 0usize;
        for &p in preds.neighbors(header) {
            if !in_loop[p] {
                outside_pred = Some(p);
                outside_count += 1;
                if outside_count > 1 {
                    break;
                }
            }
        }
        if outside_count != 1 {
            continue;
        }
        let preheader = outside_pred.expect("checked count == 1 above");
        if succs.neighbors(preheader).len() != 1
            || !matches!(
                function.blocks[preheader].terminator,
                SelectedTerminator::Jump { .. }
            )
            || (has_settlements && settled_blocks.contains(function.blocks[preheader].id.0))
        {
            continue;
        }

        // Skip loops containing calls (including Invoke/OperationInvoke terminators) so
        // hoisting does not extend live ranges or hoist across call boundaries.
        let has_call = ordered_blocks.iter().any(|&b| {
            block_instructions(&function.blocks[b]).any(|inst| is_call_like_inst(&inst.kind))
        });
        if has_call {
            continue;
        }

        // Collect all vregs defined inside `in_loop` (including terminator outputs).
        loop_defs.clear();
        for &b in ordered_blocks {
            for inst in block_instructions(&function.blocks[b]) {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        loop_defs.insert(op.virtual_register.0, ());
                    }
                }
            }
        }
        for &(vreg, b) in param_block_list.iter() {
            if in_loop[b] {
                loop_defs.insert(vreg.0, ());
            }
        }

        // Detect pass-through loop-invariant header BlockParameters: bound to `outside`
        // from `preheader` and passed back to themselves on every backedge.
        let header_id = function.blocks[header].id;
        invariant_header_params.clear();
        invariant_header_param_list.clear();
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader].terminator {
            invariant_param_candidates.clear();
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && !loop_defs.contains_key(argument.0)
                    && !is_multi_def(argument)
                    && param_block_map.get(parameter.0).copied() == Some(header)
                {
                    invariant_param_candidates.push((parameter, argument));
                }
            }
            if !invariant_param_candidates.is_empty() {
                let mut has_back_pred = false;
                for &p in preds.neighbors(header) {
                    if in_loop[p] {
                        has_back_pred = true;
                        break;
                    }
                }
                for &(param, outside) in invariant_param_candidates.iter() {
                    let all_self = has_back_pred
                        && preds
                            .neighbors(header)
                            .iter()
                            .copied()
                            .filter(|&p| in_loop[p])
                            .all(|bp| {
                                terminator_successors(&function.blocks[bp].terminator)
                                    .into_iter()
                                    .filter(|s| s.block == header_id)
                                    .all(|s| {
                                        s.bindings.iter().any(|b| {
                                            matches!(
                                                b.transport,
                                                SelectedValueTransport::Registers {
                                                    argument,
                                                    parameter,
                                                } if parameter == param && argument == param
                                            )
                                        })
                                    })
                            });
                    if all_self {
                        invariant_header_params.insert(param.0, outside);
                        invariant_header_param_list.push((param, outside));
                    }
                }
            }
        }

        // Build loop-local pointer origin overlay only when at least one pass-through
        // header param actually maps to a known pointer origin; otherwise borrow
        // the function-wide map directly without cloning or scanning the loop.
        let has_invariant_ptr_origin = invariant_header_param_list
            .iter()
            .any(|&(_, outside)| ptr_info.origins.get(&outside).is_some());
        let loop_ptr_origins: LoopPtrOrigins<'_> = if !has_invariant_ptr_origin {
            LoopPtrOrigins::base_only(&ptr_info.origins)
        } else {
            let overlay = &mut scratch.loop_ptr_overlay;
            overlay.clear();
            for &(param, outside) in invariant_header_param_list.iter() {
                if let Some(&orig) = ptr_info.origins.get(&outside) {
                    overlay.insert(param, orig);
                }
            }
            let prev = overlay.len();
            let loop_ptr_edges = scratch.loop_ptr_edges.reset();
            let lookup_origin = |overlay: &VregStampMap<(LicmPtrRoot, u32)>,
                                 vreg: VirtualRegisterId| {
                overlay
                    .get(&vreg)
                    .or_else(|| ptr_info.origins.get(&vreg))
                    .copied()
            };
            for &b in ordered_blocks {
                for inst in &function.blocks[b].instructions {
                    // Loop pointer-origin propagation tracks only CopyI64 and AddressOffset.
                    match inst.kind {
                        SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                            let dst = inst.operands[1].virtual_register;
                            if !is_multi_def(dst) {
                                let src = inst.operands[0].virtual_register;
                                if let Some(orig) = lookup_origin(overlay, src)
                                    && ptr_info.origins.get(&dst) != Some(&orig)
                                {
                                    overlay.insert(dst, orig);
                                }
                                loop_ptr_edges.push((src, dst, None));
                            }
                        }
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if inst.operands.len() == 2 =>
                        {
                            let dst = inst.operands[1].virtual_register;
                            if !is_multi_def(dst) {
                                let src = inst.operands[0].virtual_register;
                                if let Some((root, off)) = lookup_origin(overlay, src)
                                    && let Some(sum) = off.checked_add(byte_offset)
                                    && ptr_info.origins.get(&dst) != Some(&(root, sum))
                                {
                                    overlay.insert(dst, (root, sum));
                                }
                                loop_ptr_edges.push((src, dst, Some(byte_offset)));
                            }
                        }
                        SelectedInstructionKind::MaterializeI64 { .. }
                        | SelectedInstructionKind::CopyI64
                        | selected_instructions::selected_instruction_family!(packed_memory)
                        | selected_instructions::selected_instruction_family!(packed_float)
                        | selected_instructions::selected_instruction_family!(
                            packed_integer_arithmetic
                        )
                        | selected_instructions::selected_instruction_family!(packed_shifts)
                        | selected_instructions::selected_instruction_family!(
                            packed_width_changes
                        )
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
                        | selected_instructions::selected_instruction_family!(integer_arithmetic) =>
                            {}
                    }
                }
            }
            if overlay.len() != prev {
                for _ in 1..3 {
                    let round_prev = overlay.len();
                    for &(src, dst, maybe_offset) in loop_ptr_edges.iter() {
                        match maybe_offset {
                            None => {
                                if let Some(orig) = lookup_origin(overlay, src)
                                    && ptr_info.origins.get(&dst) != Some(&orig)
                                {
                                    overlay.insert(dst, orig);
                                }
                            }
                            Some(byte_offset) => {
                                if let Some((root, off)) = lookup_origin(overlay, src)
                                    && let Some(sum) = off.checked_add(byte_offset)
                                    && ptr_info.origins.get(&dst) != Some(&(root, sum))
                                {
                                    overlay.insert(dst, (root, sum));
                                }
                            }
                        }
                    }
                    if overlay.len() == round_prev {
                        break;
                    }
                }
            }
            LoopPtrOrigins::with_overlay(&ptr_info.origins, &scratch.loop_ptr_overlay)
        };

        let destination = function.blocks[preheader].id;
        let features = machine
            .availability()
            .block_entry(destination)
            .unwrap_or(AvailableFeatures::None);
        let mut has_round1_candidate = false;
        let mut has_vec_candidate = false;
        let mut has_gpr_def = false;
        let mut has_load_candidate = false;
        for &b in ordered_blocks {
            if has_settlements && settled_blocks.contains(function.blocks[b].id.0) {
                continue;
            }
            for inst in &function.blocks[b].instructions {
                if !has_vec_candidate
                    && num_vec_vregs > 0
                    && (packed_vec_load_info(&inst.kind, features.x86_features()).is_some()
                        || inst.operands.iter().any(|o| {
                            o.access == RegisterOperandAccess::Def
                                && vec_vregs.contains_key(o.virtual_register.0)
                        }))
                {
                    has_vec_candidate = true;
                }
                if !has_gpr_def
                    && num_gpr_vregs > 0
                    && (scalar_load_info(&inst.kind).is_some()
                        || inst.operands.iter().any(|o| {
                            o.access == RegisterOperandAccess::Def
                                && gpr_vregs.contains_key(o.virtual_register.0)
                        }))
                {
                    has_gpr_def = true;
                }
                if has_round1_candidate && has_load_candidate {
                    if (has_vec_candidate || num_vec_vregs == 0)
                        && (has_gpr_def || num_gpr_vregs == 0)
                    {
                        break;
                    }
                    continue;
                }
                let is_vec_load =
                    packed_vec_load_info(&inst.kind, features.x86_features()).is_some();
                let is_scalar_load = !is_vec_load && scalar_load_info(&inst.kind).is_some();
                let is_pure =
                    !is_vec_load && !is_scalar_load && can_move_pure_register(inst, features);
                if !is_pure && !is_vec_load && !is_scalar_load {
                    continue;
                }
                let implicit_uses_ok = inst.implicit_uses.is_empty()
                    || matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. });
                if !implicit_uses_ok
                    || !inst.implicit_defs.is_empty()
                    || (!inst.clobbers.is_empty() && b != header)
                    || !inst
                        .operands
                        .iter()
                        .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber)
                    || !inst
                        .operands
                        .iter()
                        .any(|o| o.access == RegisterOperandAccess::Def)
                    || !inst.operands.iter().all(|o| match o.access {
                        RegisterOperandAccess::Def => {
                            !is_multi_def(o.virtual_register)
                                && !protected_same_home_vregs.contains(o.virtual_register.0)
                                && def_counts.get(o.virtual_register.0).copied() == Some(1)
                        }
                        RegisterOperandAccess::Use => true,
                        RegisterOperandAccess::UseDef => false,
                    })
                {
                    continue;
                }
                if is_vec_load || is_scalar_load {
                    has_load_candidate = true;
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        if !loop_defs.contains_key(ptr_vreg.0)
                            || invariant_header_params.contains_key(ptr_vreg.0)
                            || loop_ptr_origins.get(&ptr_vreg).is_some()
                        {
                            has_round1_candidate = true;
                        }
                    }
                } else {
                    let uses_invariant = inst.operands.iter().all(|o| match o.access {
                        RegisterOperandAccess::Use => {
                            !loop_defs.contains_key(o.virtual_register.0)
                                || invariant_header_params.contains_key(o.virtual_register.0)
                        }
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => true,
                    });
                    if uses_invariant {
                        has_round1_candidate = true;
                    }
                }
            }
        }
        if !has_round1_candidate {
            continue;
        }
        let write_summary = if has_load_candidate {
            analyze_loop_writes_with_scratch(
                function,
                ordered_blocks,
                loop_ptr_origins,
                write_scratch,
                false,
            )
        } else {
            LoopWriteSummary {
                has_any_write: false,
                has_unknown_write: false,
                has_unknown_ptr_write: false,
                written_locals: SmallSet::new(),
                written_incoming: SmallSet::new(),
                written_places: FlatSet::new(),
                written_descriptor_places: FlatSet::new(),
            }
        };
        let peak_live_gprs = if has_gpr_def {
            pressure_scratch.compute_loop_peak_class_live(
                function,
                LoopPressureInputs {
                    in_loop,
                    ordered: ordered_blocks,
                    succs: &succs,
                    blocks_sorted,
                    block_index_by_id,
                    class_vreg_ordinal: gpr_vregs,
                    num_class_vregs: num_gpr_vregs,
                    block_params_csr,
                },
            )
        } else {
            0
        };
        let (vec_max_peak, vec_hoisting_possible) = if has_vec_candidate {
            let peak_live_vecs = pressure_scratch.prepare_loop_class_pressure_tracker(
                function,
                LoopPressureInputs {
                    in_loop,
                    ordered: ordered_blocks,
                    succs: &succs,
                    blocks_sorted,
                    block_index_by_id,
                    class_vreg_ordinal: vec_vregs,
                    num_class_vregs: num_vec_vregs,
                    block_params_csr,
                },
            );
            let instructions = ordered_blocks.iter().flat_map(|&index| {
                let block = &function.blocks[index];
                block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator)))
            });
            let bank = LoopVectorBank::for_loop(
                features.x86_features(),
                instructions,
                &vector_classes[..2],
                vector_classes[2],
                &eligible_short,
            );
            let allocatable_vecs = usize::from(machine.vector_bank_capacity(destination, bank));
            let is_three_address_vec = match features {
                AvailableFeatures::X86_64(x86_features) => {
                    x86_features.contains(X86TargetFeature::Avx)
                }
                AvailableFeatures::Aarch64(_) => true,
                AvailableFeatures::None => false,
            };
            let vec_pressure_reserve = if is_three_address_vec {
                VEC_PRESSURE_RESERVE_THREE_ADDRESS
            } else {
                VEC_PRESSURE_RESERVE_TWO_ADDRESS
            };
            let max_peak = allocatable_vecs.saturating_sub(vec_pressure_reserve);
            (max_peak, peak_live_vecs <= max_peak)
        } else {
            (0, false)
        };
        let gpr_pressure_budget = allocatable_gprs
            .saturating_sub(gpr_pressure_reserve(allocatable_gprs))
            .saturating_sub(peak_live_gprs);
        let expensive_gpr_pressure_budget = allocatable_gprs
            .saturating_sub(if allocatable_gprs >= 24 {
                4
            } else {
                gpr_pressure_reserve(allocatable_gprs)
            })
            .saturating_sub(peak_live_gprs);
        let gpr_headroom = expensive_gpr_pressure_budget.min(if allocatable_gprs >= 24 {
            MAX_HOISTED_SCALAR_LOADS_AARCH64
        } else {
            MAX_HOISTED_SCALAR_LOADS_X86_64
        });

        let mut hoisted_scalar_count = 0usize;
        let mut hoisted_gpr_count = 0usize;
        let mut hoisted_vec_load_count = 0usize;
        let mut hoisted_scalar_load_count = 0usize;
        struct HoistedImageAddressEntry {
            register: VirtualRegisterId,
            alignment: u8,
            live_in_loop: bool,
        }
        let mut hoisted_address_offsets: SmallMap<(VirtualRegisterId, u32), VirtualRegisterId> =
            SmallMap::new();
        let mut hoisted_constants: SmallMap<u64, VirtualRegisterId> = SmallMap::new();
        let mut hoisted_image_addresses: SmallMap<LicmPtrRoot, HoistedImageAddressEntry> =
            SmallMap::new();
        let mut hoisted_vec_loads: SmallMap<PackedLoadKey, VirtualRegisterId> = SmallMap::new();
        let mut hoisted_scalar_loads: SmallMap<(LicmPtrRoot, u32, u32), VirtualRegisterId> =
            SmallMap::new();
        cse_remap.clear();
        let mut any_cse_remap = false;
        hoisted_mem_insts.clear();
        let mut any_hoisted_mem = false;
        deleted_mem_insts.clear();
        let mut any_deleted_mem = false;

        // Precompute ephemeral GPR producers whose only uses are hoistable vector
        // consumers (invariant `PackedLoad*` or GPR->vector transfers) inside this
        // loop. Hoisting such a producer into the preheader adds zero live GPRs
        // inside the loop because it dies immediately at its preheader consumer.
        // Only uses inside this loop can populate the consumer table.
        // Check for a candidate before visiting every use outside the loop.
        non_ephemeral_gprs.clear();
        ephemeral_vec_consumers.clear();
        ephemeral_transfer_uses.clear();
        let is_vector_transfer = |instruction: &SelectedInstruction| {
            instruction.operands.iter().any(|operand| {
                operand.access == RegisterOperandAccess::Use
                    && gpr_vregs.contains_key(operand.virtual_register.0)
            }) && instruction.operands.iter().any(|operand| {
                operand.access == RegisterOperandAccess::Def
                    && vec_vregs.contains_key(operand.virtual_register.0)
            }) && can_move_pure_register(instruction, features)
        };
        if vec_hoisting_possible
            && ordered_blocks.iter().any(|&index| {
                function.blocks[index]
                    .instructions
                    .iter()
                    .any(|instruction| {
                        packed_vec_load_info(&instruction.kind, features.x86_features()).is_some()
                            || is_vector_transfer(instruction)
                    })
            })
        {
            for (b_idx, block) in function.blocks.iter().enumerate() {
                let block_in_loop = in_loop[b_idx];
                let can_transfer_to_term = block_in_loop
                    && can_transfer_block_provenance_to_terminator(&block.terminator)
                    && terminator_instruction(&block.terminator)
                        .provenance
                        .work_settles_only_claimed_sites();
                let last_barrier_idx = block_in_loop
                    .then(|| {
                        block.instructions.iter().rposition(|instruction| {
                            inst_blocks_provenance_transfer_to_terminator(instruction, features)
                        })
                    })
                    .flatten();
                if block_in_loop {
                    compute_pre_barrier_local_host_slots(block, features, local_transfer_slots);
                }
                for (inst_idx, inst) in block.instructions.iter().enumerate() {
                    if !block_in_loop {
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && gpr_vregs.contains_key(op.virtual_register.0)
                            {
                                non_ephemeral_gprs.insert(op.virtual_register.0);
                            }
                        }
                        continue;
                    }
                    let can_transfer_work = (can_transfer_to_term
                        && last_barrier_idx.is_none_or(|barrier| barrier <= inst_idx))
                        || local_transfer_slots[inst_idx];
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (inst.provenance.edges_slice().is_empty()
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work);
                    let consumer_meta_ok = prov_ok
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.clobbers.is_empty()
                        && inst.operands.iter().all(|o| {
                            o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber
                        })
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !is_multi_def(o.virtual_register)
                                    && !protected_same_home_vregs.contains(o.virtual_register.0)
                                    && def_counts.get(o.virtual_register.0).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => true,
                            RegisterOperandAccess::UseDef => false,
                        });
                    if consumer_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width, load_form)) =
                            packed_vec_load_info(&inst.kind, features.x86_features())
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let safe_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                            Some((
                                root @ (LicmPtrRoot::ReadOnlyStatic { .. }
                                | LicmPtrRoot::ReadOnlyStaticContent { .. }),
                                base_off,
                            )) => base_off.checked_add(byte_offset).map(|t| (root, t)),
                            _ if write_summary.has_unknown_write => None,
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::SharedBorrow,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::Owned,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info.escaped_owned_params.contains(&place)
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::Local(slot), base_off))
                                if !ptr_info.escaped_locals.contains(&slot)
                                    && !write_summary.written_locals.contains(&slot) =>
                            {
                                let slot_size = slot_size_of(slot);
                                base_off
                                    .checked_add(byte_offset)
                                    .filter(|t| {
                                        (*t as usize)
                                            .checked_add(load_width as usize)
                                            .is_some_and(|end| end <= slot_size)
                                    })
                                    .map(|t| (root, t))
                            }
                            _ => None,
                        };
                        if let Some((root, total_off)) = safe_key {
                            if gpr_vregs.contains_key(ptr_vreg.0) {
                                ephemeral_vec_consumers
                                    .get_or_insert_with(ptr_vreg.0, Vec::new)
                                    .push(EphemeralVecConsumer::VecLoad {
                                        cse_key: (root, total_off, load_form),
                                    });
                            }
                            continue;
                        }
                    }
                    if consumer_meta_ok && is_vector_transfer(inst) {
                        let all_uses = EphemeralVecTransferUses::push_from_operands(
                            ephemeral_transfer_uses,
                            &inst.operands,
                        );
                        for &u in all_uses.as_slice(ephemeral_transfer_uses) {
                            if gpr_vregs.contains_key(u.0) {
                                ephemeral_vec_consumers
                                    .get_or_insert_with(u.0, Vec::new)
                                    .push(EphemeralVecConsumer::VecTransfer {
                                        other_uses: all_uses,
                                    });
                            }
                        }
                        continue;
                    }
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Def)
                            && gpr_vregs.contains_key(op.virtual_register.0)
                        {
                            non_ephemeral_gprs.insert(op.virtual_register.0);
                        }
                    }
                }
                for op in &terminator_instruction(&block.terminator).operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && gpr_vregs.contains_key(op.virtual_register.0)
                    {
                        non_ephemeral_gprs.insert(op.virtual_register.0);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, reg| {
                        if matches!(
                            role,
                            EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                        ) && gpr_vregs.contains_key(reg.0)
                        {
                            non_ephemeral_gprs.insert(reg.0);
                        }
                    });
                }
            }
        }

        loop {
            let mut hoisted_any = false;
            for &b in ordered_blocks {
                if has_settlements && settled_blocks.contains(function.blocks[b].id.0) {
                    continue;
                }
                let can_transfer_to_term =
                    can_transfer_block_provenance_to_terminator(&function.blocks[b].terminator)
                        && terminator_instruction(&function.blocks[b].terminator)
                            .provenance
                            .work_settles_only_claimed_sites();
                let last_barrier_idx =
                    function.blocks[b]
                        .instructions
                        .iter()
                        .rposition(|instruction| {
                            inst_blocks_provenance_transfer_to_terminator(instruction, features)
                        });
                compute_pre_barrier_local_host_slots(
                    &function.blocks[b],
                    features,
                    local_transfer_slots,
                );
                let mut keep = Vec::with_capacity(function.blocks[b].instructions.len());
                let mut to_hoist = Vec::new();
                // The preheader always enters the loop header. A value from
                // a conditional body or beyond a potential trap may have
                // depended on a guard that no longer precedes its definition.
                let mut hoist = |instruction: SelectedInstruction, guaranteed: bool| {
                    if !guaranteed {
                        for operand in &instruction.operands {
                            if operand.access == RegisterOperandAccess::Def {
                                scratch
                                    .speculated_definitions
                                    .insert(operand.virtual_register.0);
                                scratch.has_speculated = true;
                            }
                        }
                    }
                    to_hoist.push(instruction);
                };
                let mut pending_local_provs: Vec<SelectedInstructionProvenance> = Vec::new();
                let mut left_provs = Vec::new();
                let mut header_prefix_non_trapping = b == header;
                let movable_shift = if b == header {
                    movable_header_shift(
                        &function.blocks[b].instructions,
                        terminator_instruction(&function.blocks[preheader].terminator),
                    )
                } else {
                    None
                };

                for (inst_idx, mut inst) in std::mem::take(&mut function.blocks[b].instructions)
                    .into_iter()
                    .enumerate()
                {
                    let transfer_to_terminator = can_transfer_to_term
                        && last_barrier_idx.is_none_or(|barrier| barrier <= inst_idx);
                    if motion == Motion::ScalarBits
                        && (b != header
                            || !(if_convert::is_unconditionally_total_imm_shift(&inst.kind)
                                || matches!(
                                    inst.kind,
                                    SelectedInstructionKind::ZeroExtendU8
                                        | SelectedInstructionKind::ZeroExtendU16
                                        | SelectedInstructionKind::ZeroExtendU32
                                        | SelectedInstructionKind::SignExtendI8
                                        | SelectedInstructionKind::SignExtendI16
                                        | SelectedInstructionKind::SignExtendI32
                                )))
                    {
                        if !pending_local_provs.is_empty()
                            && is_guaranteed_local_provenance_host(&inst, features)
                        {
                            cleanup::merge_transfers(
                                &mut inst.provenance,
                                pending_local_provs.drain(..),
                            );
                        }
                        keep.push(inst);
                        continue;
                    }
                    let pure_alu_hoistable = can_move_pure_register(&inst, features);
                    // Non-trapping pure register-only ops (including Exact* ALU ops whose
                    // discharged obligations remain accounted for on the source block's
                    // terminator) can transfer work/obligations to the terminator after
                    // the last barrier, or transfer obligation-free work to a guaranteed
                    // surviving non-barrier host strictly before the next barrier;
                    // memory loads must still have empty obligations so bounds-guarded
                    // loads never hoist.
                    let prov_ok_for_pure = is_pure_provenance(&inst.provenance)
                        || (inst.provenance.edges_slice().is_empty()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && (transfer_to_terminator
                                || (!inst.provenance.has_any_obligations()
                                    && local_transfer_slots[inst_idx])));
                    let prov_ok = prov_ok_for_pure && !inst.provenance.has_any_obligations();
                    let implicit_uses_ok = inst.implicit_uses.is_empty()
                        || matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. });
                    let meta_without_prov_ok = implicit_uses_ok
                        && inst.implicit_defs.is_empty()
                        && (inst.clobbers.is_empty() || movable_shift == Some(inst.id))
                        && inst.operands.iter().all(|o| {
                            o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber
                        })
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !is_multi_def(o.virtual_register)
                                    && !protected_same_home_vregs.contains(o.virtual_register.0)
                                    && def_counts.get(o.virtual_register.0).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => true,
                            RegisterOperandAccess::UseDef => false,
                        });
                    let def_and_meta_ok = prov_ok && meta_without_prov_ok;
                    let uses_invariant = inst.operands.iter().all(|o| match o.access {
                        RegisterOperandAccess::Use => {
                            !loop_defs.contains_key(o.virtual_register.0)
                                || invariant_header_params.contains_key(o.virtual_register.0)
                        }
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => true,
                    });
                    let common_ok = pure_alu_hoistable && def_and_meta_ok && uses_invariant;
                    let pure_common_ok = pure_alu_hoistable
                        && prov_ok_for_pure
                        && meta_without_prov_ok
                        && uses_invariant;

                    let def_vreg = inst
                        .operands
                        .iter()
                        .find(|o| o.access == RegisterOperandAccess::Def)
                        .map(|o| o.virtual_register);
                    let defines_gpr = def_vreg.is_some_and(|v| gpr_vregs.contains_key(v.0));
                    let defines_vec = def_vreg.is_some_and(|v| vec_vregs.contains_key(v.0));
                    let is_ephemeral_vec_gpr = defines_gpr
                        && def_vreg.is_some_and(|dst| {
                            !non_ephemeral_gprs.contains(dst.0)
                                && vec_hoisting_possible
                                && hoisted_vec_load_count < MAX_HOISTED_VEC_LOADS_PER_LOOP
                                && pressure_scratch.current_peak() <= vec_max_peak
                                && ephemeral_vec_consumers.get(dst.0).is_some_and(|consumers| {
                                    !consumers.is_empty()
                                        && consumers.iter().all(|c| match c {
                                            EphemeralVecConsumer::VecLoad { .. } => true,
                                            EphemeralVecConsumer::VecTransfer { other_uses } => {
                                                other_uses
                                                    .as_slice(ephemeral_transfer_uses)
                                                    .iter()
                                                    .all(|u| {
                                                        *u == dst
                                                            || !loop_defs.contains_key(u.0)
                                                            || invariant_header_params
                                                                .contains_key(u.0)
                                                    })
                                            }
                                        })
                                        && consumers.iter().any(|c| match c {
                                            EphemeralVecConsumer::VecLoad { cse_key } => {
                                                !hoisted_vec_loads.contains_key(cse_key)
                                            }
                                            EphemeralVecConsumer::VecTransfer { .. } => true,
                                        })
                                })
                        });
                    let gpr_hoist_allowed = if !defines_gpr || is_ephemeral_vec_gpr {
                        true
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if byte_offset < 4096
                    ) || matches!(
                        inst.kind,
                        SelectedInstructionKind::MaterializeI64 { value }
                            if integer_value_to_u64(value.into_integer_value())
                                .is_some_and(|imm| imm <= 0xffff || (!imm) <= 0xffff)
                    ) || matches!(
                        inst.kind,
                        SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
                            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                    ) {
                        // A 1-cycle immediate op cannot be rematerialized if spilled;
                        // only hoist it when comfortable GPR headroom remains.
                        hoisted_gpr_count + CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE < gpr_pressure_budget
                    } else if matches!(inst.kind, SelectedInstructionKind::ImageAddress { .. })
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::MaterializeI64 { value }
                                if integer_value_to_u64(value.into_integer_value())
                                    .is_none_or(|imm| imm > 0xffff && (!imm) > 0xffff)
                        )
                    {
                        hoisted_gpr_count < expensive_gpr_pressure_budget
                    } else {
                        hoisted_gpr_count < gpr_pressure_budget
                    };
                    let vec_hoist_allowed = !defines_vec
                        || (vec_hoisting_possible
                            && hoisted_vec_load_count < MAX_HOISTED_VEC_LOADS_PER_LOOP
                            && def_vreg.is_some_and(|dst| {
                                pressure_scratch.peak_with_hoisted_vreg(dst) <= vec_max_peak
                            }));

                    if common_ok
                        && let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let base_vreg = invariant_header_params
                            .get(inst.operands[0].virtual_register.0)
                            .copied()
                            .unwrap_or(inst.operands[0].virtual_register);
                        let dst_vreg = inst.operands[1].virtual_register;
                        if let Some(&existing) =
                            hoisted_address_offsets.get(&(base_vreg, byte_offset))
                            && !term_used_vregs.contains(dst_vreg.0)
                            && !origin_index.has_other(inst.id, dst_vreg)
                            && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                        {
                            loop_defs.remove(dst_vreg.0);
                            if !is_pure_provenance(&inst.provenance) {
                                let transferred = std::mem::take(&mut inst.provenance);
                                if transfer_to_terminator {
                                    left_provs.push(transferred);
                                } else {
                                    pending_local_provs.push(transferred);
                                }
                            }
                            cse_remap.insert(dst_vreg.0, existing);
                            any_cse_remap = true;
                            hoisted_any = true;
                            total_changed = true;
                            continue;
                        }
                    }

                    if common_ok
                        && let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                        && inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && let Some(imm) = integer_value_to_u64(value.into_integer_value())
                    {
                        let dst_vreg = inst.operands[0].virtual_register;
                        if let Some(&existing) = hoisted_constants.get(&imm)
                            && !term_used_vregs.contains(dst_vreg.0)
                            && !origin_index.has_other(inst.id, dst_vreg)
                            && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                        {
                            loop_defs.remove(dst_vreg.0);
                            if !is_pure_provenance(&inst.provenance) {
                                let transferred = std::mem::take(&mut inst.provenance);
                                if transfer_to_terminator {
                                    left_provs.push(transferred);
                                } else {
                                    pending_local_provs.push(transferred);
                                }
                            }
                            cse_remap.insert(dst_vreg.0, existing);
                            any_cse_remap = true;
                            hoisted_any = true;
                            total_changed = true;
                            continue;
                        }
                    }

                    if common_ok
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::ImageAddress {reference} if reference.is_byte_literal()
                        )
                        && inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                    {
                        let dst_vreg = inst.operands[0].virtual_register;
                        let all_consumers_are_cse_hits = defines_gpr
                            && !non_ephemeral_gprs.contains(dst_vreg.0)
                            && ephemeral_vec_consumers
                                .get(dst_vreg.0)
                                .is_some_and(|consumers| {
                                    !consumers.is_empty()
                                        && consumers.iter().all(|consumer| match consumer {
                                            EphemeralVecConsumer::VecLoad { cse_key } => {
                                                hoisted_vec_loads.contains_key(cse_key)
                                            }
                                            EphemeralVecConsumer::VecTransfer { .. } => false,
                                        })
                                });
                        if let Some(&(
                            literal_root @ (LicmPtrRoot::ReadOnlyStatic { .. }
                            | LicmPtrRoot::ReadOnlyStaticContent { .. }),
                            0,
                        )) = loop_ptr_origins.get(&dst_vreg)
                        {
                            let candidate_alignment = ptr_info
                                .literal_alignments
                                .get(dst_vreg.0)
                                .copied()
                                .unwrap_or(0);
                            if let Some(existing_entry) =
                                hoisted_image_addresses.get_mut(&literal_root)
                                && existing_entry.alignment >= candidate_alignment
                                && !term_used_vregs.contains(dst_vreg.0)
                                && !origin_index.has_other(inst.id, dst_vreg)
                                && reg_class_map.get(existing_entry.register.0)
                                    == reg_class_map.get(dst_vreg.0)
                                && (existing_entry.live_in_loop
                                    || is_ephemeral_vec_gpr
                                    || all_consumers_are_cse_hits
                                    || hoisted_gpr_count < expensive_gpr_pressure_budget)
                            {
                                if !existing_entry.live_in_loop
                                    && !is_ephemeral_vec_gpr
                                    && !all_consumers_are_cse_hits
                                {
                                    existing_entry.live_in_loop = true;
                                    hoisted_gpr_count += 1;
                                }
                                let reused_register = existing_entry.register;
                                loop_defs.remove(dst_vreg.0);
                                if !is_pure_provenance(&inst.provenance) {
                                    let transferred = std::mem::take(&mut inst.provenance);
                                    if transfer_to_terminator {
                                        left_provs.push(transferred);
                                    } else {
                                        pending_local_provs.push(transferred);
                                    }
                                }
                                cse_remap.insert(dst_vreg.0, reused_register);
                                any_cse_remap = true;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                        }
                        // When every consumer is a vector load already CSE-hoisted into the
                        // preheader, do not hoist this soon-dead ImageAddress or charge GPR budget.
                        if all_consumers_are_cse_hits {
                            if !pending_local_provs.is_empty()
                                && is_guaranteed_local_provenance_host(&inst, features)
                            {
                                cleanup::merge_transfers(
                                    &mut inst.provenance,
                                    pending_local_provs.drain(..),
                                );
                            }
                            keep.push(inst);
                            continue;
                        }
                    }

                    if pure_common_ok
                        && (is_ephemeral_vec_gpr || hoisted_scalar_count < MAX_HOISTED_PER_LOOP)
                        && gpr_hoist_allowed
                        && vec_hoist_allowed
                    {
                        for op in &mut inst.operands {
                            if op.access == RegisterOperandAccess::Use
                                && let Some(&outside) =
                                    invariant_header_params.get(op.virtual_register.0)
                            {
                                op.virtual_register = outside;
                            } else if op.access == RegisterOperandAccess::Def {
                                loop_defs.remove(op.virtual_register.0);
                            }
                        }
                        if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                            && inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def
                        {
                            let _ = hoisted_address_offsets.lookup_or_insert(
                                (inst.operands[0].virtual_register, byte_offset),
                                inst.operands[1].virtual_register,
                            );
                        } else if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                            && inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && let Some(imm) = integer_value_to_u64(value.into_integer_value())
                        {
                            let _ = hoisted_constants
                                .lookup_or_insert(imm, inst.operands[0].virtual_register);
                        } else if matches!(
                            inst.kind,
                            SelectedInstructionKind::ImageAddress {reference} if reference.is_byte_literal()
                        ) && inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                        {
                            let dst_vreg = inst.operands[0].virtual_register;
                            if let Some(&(
                                literal_root @ (LicmPtrRoot::ReadOnlyStatic { .. }
                                | LicmPtrRoot::ReadOnlyStaticContent { .. }),
                                0,
                            )) = loop_ptr_origins.get(&dst_vreg)
                            {
                                let hoisted_alignment = ptr_info
                                    .literal_alignments
                                    .get(dst_vreg.0)
                                    .copied()
                                    .unwrap_or(0);
                                let should_record = hoisted_image_addresses
                                    .get(&literal_root)
                                    .is_none_or(|existing| existing.alignment < hoisted_alignment);
                                if should_record {
                                    hoisted_image_addresses.insert(
                                        literal_root,
                                        HoistedImageAddressEntry {
                                            register: dst_vreg,
                                            alignment: hoisted_alignment,
                                            live_in_loop: !is_ephemeral_vec_gpr,
                                        },
                                    );
                                }
                            }
                        }
                        let inlined_literal_op = matches!(
                            inst.kind,
                            SelectedInstructionKind::ImageAddress {reference} if matches!(function.payloads.image(reference),Some(SelectedImageAddressReference::InlinedByteLiteral { .. }))
                        )
                        .then(|| inst.provenance.operations_slice().last().copied())
                        .flatten();
                        if !is_pure_provenance(&inst.provenance) {
                            let transferred = std::mem::take(&mut inst.provenance);
                            if transfer_to_terminator {
                                left_provs.push(transferred);
                            } else {
                                pending_local_provs.push(transferred);
                            }
                        }
                        if let SelectedInstructionKind::ImageAddress { reference } = inst.kind
                            && let Some(SelectedImageAddressReference::ByteLiteral {
                                operation,
                                ..
                            }) = function.payloads.image(reference)
                        {
                            inst.provenance.extend_operations([operation]);
                        } else if let Some(operation) = inlined_literal_op {
                            inst.provenance.extend_operations([operation]);
                        }
                        hoist(inst, header_prefix_non_trapping);
                        if !is_ephemeral_vec_gpr {
                            hoisted_scalar_count += 1;
                            if defines_gpr {
                                hoisted_gpr_count += 1;
                            }
                        }
                        if defines_vec {
                            if let Some(dst) = def_vreg {
                                pressure_scratch.commit_hoisted_vreg(dst);
                            }
                            hoisted_vec_load_count += 1;
                        }
                        hoisted_any = true;
                        total_changed = true;
                        continue;
                    }

                    if def_and_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width, load_form)) =
                            packed_vec_load_info(&inst.kind, features.x86_features())
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let resolved_ptr = if !loop_defs.contains_key(ptr_vreg.0) {
                            Some(ptr_vreg)
                        } else if let Some(&outside) = invariant_header_params.get(ptr_vreg.0) {
                            Some(outside)
                        } else if let Some(&(LicmPtrRoot::StructuralParam { place, .. }, 0)) =
                            loop_ptr_origins.get(&ptr_vreg)
                            && let Some(&(root_vreg, def_block)) =
                                ptr_info.param_root_vreg.get(&place)
                            && !loop_defs.contains_key(root_vreg.0)
                            && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                        {
                            Some(root_vreg)
                        } else {
                            None
                        };

                        let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                            Some((
                                root @ (LicmPtrRoot::ReadOnlyStatic { .. }
                                | LicmPtrRoot::ReadOnlyStaticContent { .. }),
                                base_off,
                            )) => base_off.checked_add(byte_offset).map(|t| (root, t)),
                            _ if write_summary.has_unknown_write => None,
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::SharedBorrow,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::Owned,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info.escaped_owned_params.contains(&place)
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::Local(slot), base_off))
                                if !ptr_info.escaped_locals.contains(&slot)
                                    && !write_summary.written_locals.contains(&slot) =>
                            {
                                let slot_size = slot_size_of(slot);
                                base_off
                                    .checked_add(byte_offset)
                                    .filter(|t| {
                                        (*t as usize)
                                            .checked_add(load_width as usize)
                                            .is_some_and(|end| end <= slot_size)
                                    })
                                    .map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::Incoming {
                                    parameter_index,
                                    abi_stack_byte_offset,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info
                                    .escaped_incoming
                                    .contains(&(parameter_index, abi_stack_byte_offset))
                                && !write_summary
                                    .written_incoming
                                    .contains(&(parameter_index, abi_stack_byte_offset))
                                && header_prefix_non_trapping =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::External(_), base_off))
                                if resolved_ptr.is_some()
                                    && !write_summary.has_any_write
                                    && header_prefix_non_trapping =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            None if resolved_ptr.is_some()
                                && !write_summary.has_any_write
                                && header_prefix_non_trapping =>
                            {
                                resolved_ptr.map(|ep| (LicmPtrRoot::External(ep), byte_offset))
                            }
                            _ => None,
                        };

                        if let Some((root, total_off)) = safe_load_key {
                            let cse_key = (root, total_off, load_form);
                            if let Some(&existing) = hoisted_vec_loads.get(&cse_key)
                                && !term_used_vregs.contains(dst_vreg.0)
                                && !origin_index.has_other(inst.id, dst_vreg)
                                && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                            {
                                loop_defs.remove(dst_vreg.0);
                                if !is_pure_provenance(&inst.provenance) {
                                    let transferred = std::mem::take(&mut inst.provenance);
                                    if transfer_to_terminator {
                                        left_provs.push(transferred);
                                    } else {
                                        pending_local_provs.push(transferred);
                                    }
                                }
                                deleted_mem_insts.insert(inst.id.0);
                                any_deleted_mem = true;
                                cse_remap.insert(dst_vreg.0, existing);
                                any_cse_remap = true;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                            if let Some(effective_ptr) = resolved_ptr
                                && vec_hoisting_possible
                                && hoisted_vec_load_count < MAX_HOISTED_VEC_LOADS_PER_LOOP
                                && pressure_scratch.peak_with_hoisted_vreg(dst_vreg) <= vec_max_peak
                            {
                                inst.operands[0].virtual_register = effective_ptr;
                                loop_defs.remove(dst_vreg.0);
                                if !is_pure_provenance(&inst.provenance) {
                                    let transferred = std::mem::take(&mut inst.provenance);
                                    if transfer_to_terminator {
                                        left_provs.push(transferred);
                                    } else {
                                        pending_local_provs.push(transferred);
                                    }
                                }
                                hoisted_vec_loads.insert(cse_key, dst_vreg);
                                hoisted_mem_insts.insert(inst.id.0);
                                any_hoisted_mem = true;
                                hoist(inst, header_prefix_non_trapping);
                                pressure_scratch.commit_hoisted_vreg(dst_vreg);
                                hoisted_vec_load_count += 1;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                        }
                    }

                    if def_and_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width)) = scalar_load_info(&inst.kind)
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let resolved_ptr = if !loop_defs.contains_key(ptr_vreg.0) {
                            Some(ptr_vreg)
                        } else if let Some(&outside) = invariant_header_params.get(ptr_vreg.0) {
                            Some(outside)
                        } else if let Some(&(LicmPtrRoot::StructuralParam { place, .. }, 0)) =
                            loop_ptr_origins.get(&ptr_vreg)
                            && let Some(&(root_vreg, def_block)) =
                                ptr_info.param_root_vreg.get(&place)
                            && !loop_defs.contains_key(root_vreg.0)
                            && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                        {
                            Some(root_vreg)
                        } else {
                            None
                        };
                        if let Some(effective_ptr) = resolved_ptr {
                            let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                                Some((
                                    root @ (LicmPtrRoot::ReadOnlyStatic { .. }
                                    | LicmPtrRoot::ReadOnlyStaticContent { .. }),
                                    base_off,
                                )) => base_off.checked_add(byte_offset).map(|t| (root, t)),
                                _ if write_summary.has_unknown_write => None,
                                Some((
                                    root @ LicmPtrRoot::StructuralParam { place, access },
                                    base_off,
                                )) if !write_summary.has_unknown_ptr_write => {
                                    let total_off = base_off.checked_add(byte_offset);
                                    let is_view_descriptor_word = load_width == 8
                                        && view_places.binary_search(&place).is_ok()
                                        && total_off.is_some_and(|t| matches!(t, 0 | 8))
                                        && !write_summary
                                            .written_descriptor_places
                                            .contains(&place);
                                    if is_view_descriptor_word {
                                        total_off.map(|t| (root, t))
                                    } else if access == StructuralAccess::SharedBorrow
                                        && !write_summary.written_places.contains(&place)
                                    {
                                        total_off.map(|t| (root, t))
                                    } else if access == StructuralAccess::Owned
                                        && !ptr_info.escaped_owned_params.contains(&place)
                                        && !write_summary.written_places.contains(&place)
                                    {
                                        total_off.map(|t| (root, t))
                                    } else {
                                        None
                                    }
                                }
                                Some((root @ LicmPtrRoot::Local(slot), base_off))
                                    if !ptr_info.escaped_locals.contains(&slot)
                                        && !write_summary.written_locals.contains(&slot) =>
                                {
                                    let slot_size = slot_size_of(slot);
                                    base_off
                                        .checked_add(byte_offset)
                                        .filter(|t| {
                                            (*t as usize)
                                                .checked_add(load_width as usize)
                                                .is_some_and(|end| end <= slot_size)
                                        })
                                        .map(|t| (root, t))
                                }
                                Some((
                                    root @ LicmPtrRoot::Incoming {
                                        parameter_index,
                                        abi_stack_byte_offset,
                                    },
                                    base_off,
                                )) if !write_summary.has_unknown_ptr_write
                                    && !ptr_info
                                        .escaped_incoming
                                        .contains(&(parameter_index, abi_stack_byte_offset))
                                    && !write_summary
                                        .written_incoming
                                        .contains(&(parameter_index, abi_stack_byte_offset)) =>
                                {
                                    base_off
                                        .checked_add(byte_offset)
                                        .filter(|t| {
                                            header_prefix_non_trapping
                                                || t.checked_add(load_width)
                                                    .is_some_and(|end| end <= 8)
                                        })
                                        .map(|t| (root, t))
                                }
                                Some((root @ LicmPtrRoot::External(_), base_off))
                                    if !write_summary.has_any_write
                                        && header_prefix_non_trapping =>
                                {
                                    base_off.checked_add(byte_offset).map(|t| (root, t))
                                }
                                None if !write_summary.has_any_write
                                    && header_prefix_non_trapping =>
                                {
                                    Some((LicmPtrRoot::External(effective_ptr), byte_offset))
                                }
                                _ => None,
                            };

                            if let Some((root, total_off)) = safe_load_key {
                                let cse_key = (root, total_off, load_width);
                                if let Some(&existing) = hoisted_scalar_loads.get(&cse_key)
                                    && !term_used_vregs.contains(dst_vreg.0)
                                    && !origin_index.has_other(inst.id, dst_vreg)
                                    && reg_class_map.get(existing.0)
                                        == reg_class_map.get(dst_vreg.0)
                                {
                                    loop_defs.remove(dst_vreg.0);
                                    if !is_pure_provenance(&inst.provenance) {
                                        let transferred = std::mem::take(&mut inst.provenance);
                                        if transfer_to_terminator {
                                            left_provs.push(transferred);
                                        } else {
                                            pending_local_provs.push(transferred);
                                        }
                                    }
                                    deleted_mem_insts.insert(inst.id.0);
                                    any_deleted_mem = true;
                                    cse_remap.insert(dst_vreg.0, existing);
                                    any_cse_remap = true;
                                    hoisted_any = true;
                                    total_changed = true;
                                    continue;
                                }
                                if hoisted_scalar_load_count < gpr_headroom
                                    && hoisted_gpr_count < expensive_gpr_pressure_budget
                                {
                                    inst.operands[0].virtual_register = effective_ptr;
                                    loop_defs.remove(dst_vreg.0);
                                    if !is_pure_provenance(&inst.provenance) {
                                        let transferred = std::mem::take(&mut inst.provenance);
                                        if transfer_to_terminator {
                                            left_provs.push(transferred);
                                        } else {
                                            pending_local_provs.push(transferred);
                                        }
                                    }
                                    hoisted_scalar_loads.insert(cse_key, dst_vreg);
                                    hoisted_mem_insts.insert(inst.id.0);
                                    any_hoisted_mem = true;
                                    hoist(inst, header_prefix_non_trapping);
                                    hoisted_scalar_load_count += 1;
                                    hoisted_gpr_count += 1;
                                    hoisted_any = true;
                                    total_changed = true;
                                    continue;
                                }
                            }
                        }
                    }

                    if header_prefix_non_trapping && !pure_alu_hoistable {
                        header_prefix_non_trapping = false;
                    }
                    if !pending_local_provs.is_empty()
                        && is_guaranteed_local_provenance_host(&inst, features)
                    {
                        cleanup::merge_transfers(
                            &mut inst.provenance,
                            pending_local_provs.drain(..),
                        );
                    }
                    keep.push(inst);
                }
                debug_assert!(
                    pending_local_provs.is_empty(),
                    "pre-barrier local provenance must drain onto a surviving local host"
                );
                function.blocks[b].instructions = keep;
                if !left_provs.is_empty() {
                    let tp = cleanup::term_prov_mut(&mut function.blocks[b].terminator);
                    cleanup::merge_transfers(tp, left_provs);
                }
                if !to_hoist.is_empty() {
                    function.blocks[preheader].instructions.extend(to_hoist);
                }
            }
            if !hoisted_any {
                break;
            }
        }

        if any_hoisted_mem {
            let preheader_source_block = function.blocks[preheader].source_block();
            for access in &mut function.memory_accesses {
                if hoisted_mem_insts.contains(access.instruction.0)
                    && matches!(access.origin, SelectedMemoryAccessOrigin::Block(_))
                {
                    access.origin = SelectedMemoryAccessOrigin::Block(preheader_source_block);
                }
            }
        }
        if any_deleted_mem {
            function
                .memory_accesses
                .retain(|access| !deleted_mem_insts.contains(access.instruction.0));
        }

        if any_cse_remap {
            for block in &mut function.blocks {
                for inst in &mut block.instructions {
                    for op in &mut inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Use) {
                            let mut cur = op.virtual_register;
                            while let Some(&next) = cse_remap.get(cur.0) {
                                cur = next;
                            }
                            op.virtual_register = cur;
                        }
                    }
                }
            }
        }
    }

    let outcome = if total_changed {
        HoistOutcome::Changed
    } else {
        HoistOutcome::Unchanged
    };
    (outcome, Some((blocks_sorted, entry_idx, doms)))
}
