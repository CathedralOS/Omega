// We implement `SelectedAcyclicCallInlining`: bottom-up acyclic internal-call
// inlining over selected functions, followed by CFG cleanup and compaction.
// The rewrite runs only when selected by the build
// (`../structural_rewrites/structural_rewrites.rs`); programs lower without it.
//
// `inline_and_simplify` delegates to `baseline_simd::inline_with_policy`, which
// orders functions bottom-up via Tarjan SCCs so callees are simplified before
// their callers. For each eligible call site, `check_inline_eligibility` builds
// an `InlinedPlan` verifying instruction, block, local-frame-byte, and
// byte-literal growth budgets, register/stack parameter matching, block
// parameter transfers, and optional tail-call demotion. `apply_inline` then:
// 1. Clones callee locals and caller outgoing stack arguments into private
//    `LocalStorageSlotId::Inlined { call_site, slot_index }` slots.
// 2. Allocates fresh virtual registers and block IDs, attributing every cloned
//    block, edge, instruction, and memory access to the caller's
//    `CallSiteOwner::Operation(call_op)` so Stage 15 provenance stays intact.
// 3. Emits argument copies (direct register copies or float-to-bits/bits-to-float
//    roundtrips when a target lacks a direct float register copy), remaps
//    `ByteLiteral` image addresses to `InlinedByteLiteral` carrying the original
//    callee machine, and wires return copies or tail exits.
// 4. Materializes internal callee `BlockParameter` edges as shared-destination
//    register copies (or private 8-byte frame slots for structural-case joins).

// We intentionally refuse to inline:
// - Cyclic/recursive callees (including self-recursion) and callees with
//   assembly returns or hardware entries, which observe the real exit ABI.
// - Callers or callees with `normalized_foreign_calls` or callee
//   `boundary_settlements`, which Stage 09 matches by exact call site and
//   return-transport span.
// - Non-authored calls (provider/entry) and calls with `suspension_crossing`,
//   where inlining would erase the parent resume point.
// - Callees with `ActivationOwner` registers, non-byte-literal `ImageAddress`
//   references, dedicated local slots, or outgoing stack arguments from more
//   than one call site.

// Sibling modules split the supporting mechanics:
// - `baseline_simd.rs`: bottom-up SCC driver, `InlineEnv` builder, and
//   opportunistic baseline SIMD leaf normalization.
// - `cfg_cleanup.rs`: post-inline edge-transfer folding, trivial jump
//   threading, single-predecessor block merging, x86-64 float min/max diamond
//   folding, and float-bit roundtrip cancellation.
// - `provenance.rs`: splitting call-site provenance across entry and tail exits.
// - `copied_calls.rs`: independent post-expansion witness verifier (`test` /
//   `dag-bytes` feature only).
// - `tests.rs`: unit tests for eligibility, provenance, stack slots, and cleanup.

use crate::selected_rewrites::structural_rewrites::{StructuralRewriteError, instruction_from_row};
mod baseline_simd;
pub(crate) use baseline_simd::normalize_baseline_simd;
use baseline_simd::total_instructions;
pub(crate) mod const_arg_specialization;
#[cfg(any(test, feature = "dag-bytes"))]
mod copied_calls;
mod provenance;
use provenance::split_call_site_provenance;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterViewId,
};
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    FrameStorageSlotId, IeeeFloatFormat, InlinedCalleeRecord, LocalStorageSlotId,
    OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlock, SelectedBlockId,
    SelectedBlockOrigin, SelectedBlocks, SelectedCallTarget, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedImageAddressReference,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedOutgoingArgumentSlot, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_instruction_mut,
    terminator_successors, terminator_successors_mut,
};
use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType};
use target_vocabulary::{CallSiteOwner, NativeCallOrigin};

use std::hash::{Hash, Hasher};

const FLAT_ID_TABLE_INLINE_LIMIT: usize = 16;

struct FlatKeyHasher {
    state: u64,
}

impl FlatKeyHasher {
    #[inline]
    fn new() -> Self {
        Self {
            state: 0xcbf2_9ce4_8422_2325,
        }
    }

    #[inline]
    fn mix(&mut self, word: u64) {
        self.state ^= word;
        self.state = self.state.wrapping_mul(0x0000_0100_0000_01b3);
    }

    #[inline]
    fn hash_key<K: Hash>(key: &K) -> usize {
        let mut hasher = Self::new();
        key.hash(&mut hasher);
        hasher.finish() as usize
    }
}

impl Hasher for FlatKeyHasher {
    #[inline]
    fn finish(&self) -> u64 {
        let mixed = (self.state ^ (self.state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb)
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.mix(u64::from(byte));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.mix(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.mix(value as u64);
    }
}

#[inline]
fn flat_table_capacity(expected_entries: usize) -> usize {
    expected_entries
        .saturating_mul(10)
        .div_ceil(7)
        .next_power_of_two()
        .max(FLAT_ID_TABLE_INLINE_LIMIT * 4)
}

/// Compact inline-to-open-addressed map for function-local IDs (O(1) lookup and
/// insert, zero tree nodes). Never iterated, so slot order does not affect output.
enum FlatIdMap<K, V> {
    Inline(Vec<(K, V)>), // Linear scan up to `FLAT_ID_TABLE_INLINE_LIMIT` entries to avoid hashing tiny callees.
    Table {
        slots: Box<[Option<(K, V)>]>, // Always a power-of-two length so `& (len - 1)` replaces modulo.
        occupied: usize,
    },
}

impl<K: Eq + Hash, V> FlatIdMap<K, V> {
    fn new() -> Self {
        Self::Inline(Vec::new())
    }

    fn with_capacity(capacity: usize) -> Self {
        if capacity <= FLAT_ID_TABLE_INLINE_LIMIT {
            Self::Inline(Vec::with_capacity(capacity))
        } else {
            let slot_count = flat_table_capacity(capacity);
            let mut slots = Vec::with_capacity(slot_count);
            slots.resize_with(slot_count, || None);
            Self::Table {
                slots: slots.into_boxed_slice(),
                occupied: 0,
            }
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Self::Inline(entries) => entries.is_empty(),
            Self::Table { occupied, .. } => *occupied == 0,
        }
    }

    fn get(&self, key: &K) -> Option<&V> {
        match self {
            Self::Inline(entries) => entries
                .iter()
                .find_map(|(existing, value)| (existing == key).then_some(value)),
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = FlatKeyHasher::hash_key(key) & mask;
                loop {
                    match &slots[slot_index] {
                        None => return None,
                        Some((existing, value)) if existing == key => return Some(value),
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self {
            Self::Inline(entries) => {
                for (existing, existing_value) in entries.iter_mut() {
                    if *existing == key {
                        return Some(std::mem::replace(existing_value, value));
                    }
                }
                if entries.len() < FLAT_ID_TABLE_INLINE_LIMIT {
                    entries.push((key, value));
                    return None;
                }
                let slot_count = FLAT_ID_TABLE_INLINE_LIMIT * 4;
                let mut slots_vec = Vec::with_capacity(slot_count);
                slots_vec.resize_with(slot_count, || None);
                let mut slots = slots_vec.into_boxed_slice();
                let mut occupied = 0usize;
                for (existing_key, existing_value) in entries.drain(..) {
                    if Self::insert_into_slots(&mut slots, existing_key, existing_value).is_none() {
                        occupied += 1;
                    }
                }
                let previous = Self::insert_into_slots(&mut slots, key, value);
                if previous.is_none() {
                    occupied += 1;
                }
                *self = Self::Table { slots, occupied };
                previous
            }
            Self::Table { slots, occupied } => {
                // Grow at 70% load using integer cross-multiplication to avoid division.
                if (*occupied + 1) * 10 >= slots.len() * 7 {
                    let grown_count = slots.len() * 2;
                    let mut grown_vec = Vec::with_capacity(grown_count);
                    grown_vec.resize_with(grown_count, || None);
                    let mut grown = grown_vec.into_boxed_slice();
                    for entry in slots.iter_mut() {
                        if let Some((existing_key, existing_value)) = entry.take() {
                            Self::insert_into_slots(&mut grown, existing_key, existing_value);
                        }
                    }
                    *slots = grown;
                }
                let previous = Self::insert_into_slots(slots, key, value);
                if previous.is_none() {
                    *occupied += 1;
                }
                previous
            }
        }
    }

    fn insert_into_slots(slots: &mut [Option<(K, V)>], key: K, value: V) -> Option<V> {
        let mask = slots.len() - 1;
        let mut slot_index = FlatKeyHasher::hash_key(&key) & mask;
        loop {
            match &mut slots[slot_index] {
                None => {
                    slots[slot_index] = Some((key, value));
                    return None;
                }
                Some((existing, existing_value)) if *existing == key => {
                    return Some(std::mem::replace(existing_value, value));
                }
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
}

impl<K: Eq + Hash, V> FromIterator<(K, V)> for FlatIdMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let mut map = Self::with_capacity(iter.size_hint().0);
        for (key, value) in iter {
            map.insert(key, value);
        }
        map
    }
}

impl<K: Eq + Hash, V> std::ops::Index<&K> for FlatIdMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &V {
        self.get(key).expect("key missing from FlatIdMap")
    }
}

/// Compact inline-to-open-addressed set for function-local IDs (O(1) lookup and
/// insert). Never iterated, so slot order does not affect output.
enum FlatIdSet<K> {
    Inline(Vec<K>),
    Table {
        slots: Box<[Option<K>]>,
        occupied: usize,
    },
}

impl<K: Eq + Hash> FlatIdSet<K> {
    fn new() -> Self {
        Self::Inline(Vec::new())
    }

    fn with_capacity(capacity: usize) -> Self {
        if capacity <= FLAT_ID_TABLE_INLINE_LIMIT {
            Self::Inline(Vec::with_capacity(capacity))
        } else {
            let slot_count = flat_table_capacity(capacity);
            let mut slots = Vec::with_capacity(slot_count);
            slots.resize_with(slot_count, || None);
            Self::Table {
                slots: slots.into_boxed_slice(),
                occupied: 0,
            }
        }
    }

    fn contains(&self, key: &K) -> bool {
        match self {
            Self::Inline(entries) => entries.contains(key),
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = FlatKeyHasher::hash_key(key) & mask;
                loop {
                    match &slots[slot_index] {
                        None => return false,
                        Some(existing) if existing == key => return true,
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn insert(&mut self, key: K) -> bool {
        match self {
            Self::Inline(entries) => {
                if entries.contains(&key) {
                    return false;
                }
                if entries.len() < FLAT_ID_TABLE_INLINE_LIMIT {
                    entries.push(key);
                    return true;
                }
                let slot_count = FLAT_ID_TABLE_INLINE_LIMIT * 4;
                let mut slots_vec = Vec::with_capacity(slot_count);
                slots_vec.resize_with(slot_count, || None);
                let mut slots = slots_vec.into_boxed_slice();
                let mut occupied = 0usize;
                for existing in entries.drain(..) {
                    if Self::insert_into_slots(&mut slots, existing) {
                        occupied += 1;
                    }
                }
                let inserted = Self::insert_into_slots(&mut slots, key);
                if inserted {
                    occupied += 1;
                }
                *self = Self::Table { slots, occupied };
                inserted
            }
            Self::Table { slots, occupied } => {
                // Grow at 70% load using integer cross-multiplication to avoid division.
                if (*occupied + 1) * 10 >= slots.len() * 7 {
                    let grown_count = slots.len() * 2;
                    let mut grown_vec = Vec::with_capacity(grown_count);
                    grown_vec.resize_with(grown_count, || None);
                    let mut grown = grown_vec.into_boxed_slice();
                    for entry in slots.iter_mut() {
                        if let Some(existing) = entry.take() {
                            Self::insert_into_slots(&mut grown, existing);
                        }
                    }
                    *slots = grown;
                }
                let inserted = Self::insert_into_slots(slots, key);
                if inserted {
                    *occupied += 1;
                }
                inserted
            }
        }
    }

    fn insert_into_slots(slots: &mut [Option<K>], key: K) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = FlatKeyHasher::hash_key(&key) & mask;
        loop {
            match &slots[slot_index] {
                None => {
                    slots[slot_index] = Some(key);
                    return true;
                }
                Some(existing) if *existing == key => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
}

impl<K: Eq + Hash> FromIterator<K> for FlatIdSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let mut set = Self::with_capacity(iter.size_hint().0);
        for key in iter {
            set.insert(key);
        }
        set
    }
}

const MAX_INLINED_CALLEE_INSTRUCTIONS: usize = 1536;
const MAX_INLINED_CALLEE_BLOCKS: usize = 96;
const MAX_CALLER_INSTRUCTIONS_AFTER_INLINE: usize = 24576;
// Allow small leaf helpers (no remaining calls) to inline even into large
// hot callers (e.g. codec decode loops) that have already crossed the general
// caller instruction budget.
const SMALL_LEAF_CALLEE_INSTRUCTIONS: usize = 256;
const SMALL_LEAF_CALLEE_BLOCKS: usize = 24;
const MAX_CALLER_INSTRUCTIONS_AFTER_SMALL_LEAF_INLINE: usize = 32768;
// Cap inlined frame size so large-frame callees (e.g. struct zero-initializers)
// do not stack up non-overlapping `LocalStorageSlotId::Inlined` slots on 512 KiB stacks.
const MAX_INLINED_CALLEE_LOCAL_BYTES: u64 = 8192;
// Repeated calls clone private homes at every site. Keep large aggregates in
// the shared callee frame instead of relying on later coloring across copies.
const MAX_REPEATED_INLINE_LOCAL_BYTES: u64 = 512;
const MAX_CALLER_LOCAL_BYTES_AFTER_INLINE: u64 = 32768;
// Bound speculative promotion and the unpromoted bodies copied into callers.
// These are work limits, independent of the estimated final code size.
const MAX_PROMOTION_INPUT_INSTRUCTIONS: usize = 4096;
const MAX_PROMOTION_INPUT_LOCAL_BYTES: u64 = 32768;
const MAX_RAW_CALLER_INSTRUCTIONS: usize = 65536;
const MAX_RAW_CALLER_LOCAL_BYTES: u64 = 65536;
// Baseline wrappers and packed literal leaves share the same site and total
// growth limits. Scalar literal helpers retain their tighter budgets.
const SIMD_LEAF_INSTRUCTIONS: usize = 128;
const SIMD_LEAF_MAX_GROWTH: usize = 2048;
const MULTI_CALLSITE_BYTE_LITERAL_SCALAR_INSTRUCTIONS: usize = 48;
const MULTI_CALLSITE_BYTE_LITERAL_SCALAR_BLOCKS: usize = 4;
const MULTI_CALLSITE_BYTE_LITERAL_SCALAR_MAX_GROWTH: usize = 1024;
const LOOP_CALLSITE_BYTE_LITERAL_LEAF_INSTRUCTIONS: usize = 256;
const LOOP_CALLSITE_BYTE_LITERAL_LEAF_BLOCKS: usize = 36;
const LOOP_CALLSITE_BYTE_LITERAL_MAX_CALLER_INSTRUCTIONS: usize = 4096;

fn block_is_in_caller_loop(caller: &SelectedFunction, start_block_idx: usize) -> bool {
    let num_blocks = caller.blocks.len();
    if start_block_idx >= num_blocks {
        return false;
    }
    let mut visited = vec![false; num_blocks];
    let mut stack: Vec<usize> = Vec::new();
    for succ in terminator_successors(&caller.blocks[start_block_idx].terminator) {
        if let Some(target_idx) = caller.block_index(succ.block) {
            if target_idx == start_block_idx {
                return true;
            }
            if !visited[target_idx] {
                visited[target_idx] = true;
                stack.push(target_idx);
            }
        }
    }
    while let Some(current) = stack.pop() {
        for succ in terminator_successors(&caller.blocks[current].terminator) {
            if let Some(target_idx) = caller.block_index(succ.block) {
                if target_idx == start_block_idx {
                    return true;
                }
                if !visited[target_idx] {
                    visited[target_idx] = true;
                    stack.push(target_idx);
                }
            }
        }
    }
    false
}

pub(super) struct InlineEnv<'a> {
    pub(super) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(super) copy_row: &'a RegisterInstructionConstraint,
    pub(super) jump_row: &'a RegisterInstructionConstraint,
    pub(super) copy_class: RegisterClassId,
    pub(super) copy_128: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
    pub(super) copy_256: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
    pub(super) copy_512: Option<(
        register_model::RegisterConstraintKey,
        &'a RegisterInstructionConstraint,
        RegisterClassId,
    )>,
    pub(super) load64_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) store_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) frame_address_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) float32_to_bits_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) bits_to_float32_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) float64_to_bits_row: Option<&'a RegisterInstructionConstraint>,
    pub(super) bits_to_float64_row: Option<&'a RegisterInstructionConstraint>,
}

pub(crate) struct InlineOutcome {
    pub(crate) pruned_candidates: Vec<bool>,
    pub(crate) inlined_callees: Vec<InlinedCalleeRecord>,
}

pub(crate) fn inline_and_simplify_vec(
    functions: &mut Vec<SelectedFunction>,
    environment: &ValidatedTargetRegisterEnvironment,
    has_assembly_return: impl Fn(MachineId) -> bool + Sync,
) -> Result<InlineOutcome, StructuralRewriteError> {
    baseline_simd::inline_with_policy_vec(functions, environment, has_assembly_return, true)
}

#[cfg(test)]
pub(crate) fn inline_and_simplify(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    has_assembly_return: impl Fn(MachineId) -> bool + Sync,
) -> Result<InlineOutcome, StructuralRewriteError> {
    baseline_simd::inline_with_policy(functions, environment, has_assembly_return, true)
}

pub(super) fn validate_load64_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
        && row.operands[1].class == gp_class
}

pub(super) fn validate_store_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Use
        && row.operands[0].class == gp_class
        && row.operands[1].class == gp_class
}

pub(super) fn validate_frame_address_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 1
        && row.operands[0].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
}

pub(super) fn validate_to_bits_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[1].class == gp_class
}

pub(super) fn validate_from_bits_row(
    row: &RegisterInstructionConstraint,
    gp_class: RegisterClassId,
) -> bool {
    row.operands.len() == 2
        && row.operands[0].access == RegisterOperandAccess::Use
        && row.operands[1].access == RegisterOperandAccess::Def
        && row.operands[0].class == gp_class
}

fn float_copy_rows<'a>(
    env: &'a InlineEnv<'a>,
    scalar_type: ScalarType,
    class: RegisterClassId,
) -> Option<(
    &'a RegisterInstructionConstraint,
    &'a RegisterInstructionConstraint,
    IeeeFloatFormat,
)> {
    let format = match scalar_type {
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => IeeeFloatFormat::Binary32,
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => IeeeFloatFormat::Binary64,
        ScalarType::BooleanBits(_) | ScalarType::Integer(_) | ScalarType::Callable(_) => {
            return None;
        }
    };
    let (to_bits, from_bits) = match format {
        IeeeFloatFormat::Binary32 => (env.float32_to_bits_row?, env.bits_to_float32_row?),
        IeeeFloatFormat::Binary64 => (env.float64_to_bits_row?, env.bits_to_float64_row?),
    };
    if to_bits.operands[0].class == class && from_bits.operands[1].class == class {
        Some((to_bits, from_bits, format))
    } else {
        None
    }
}

fn can_copy_value(env: &InlineEnv<'_>, scalar_type: ScalarType, class: RegisterClassId) -> bool {
    class == env.copy_class
        || float_copy_rows(env, scalar_type, class).is_some()
        || env
            .copy_128
            .is_some_and(|(_, _, vec_class)| vec_class == class)
        || env
            .copy_256
            .is_some_and(|(_, _, vec_class)| vec_class == class)
        || env
            .copy_512
            .is_some_and(|(_, _, vector_class)| vector_class == class)
}

fn alloc_gp_scratch(
    virtual_registers: &mut Vec<VirtualRegister>,
    gp_class: RegisterClassId,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(virtual_registers.len() as u32);
    virtual_registers.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("64-bit integer type is valid"),
        ),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn emit_value_copy(
    env: &InlineEnv<'_>,
    src: VirtualRegisterId,
    dst: VirtualRegisterId,
    scalar_type: ScalarType,
    class: RegisterClassId,
    provenance: SelectedInstructionProvenance,
    virtual_registers: &mut Vec<VirtualRegister>,
    alloc_inst_id: &mut impl FnMut() -> SelectedInstructionId,
    out: &mut Vec<SelectedInstruction>,
) -> Result<SelectedInstructionId, StructuralRewriteError> {
    if class == env.copy_class {
        let id = alloc_inst_id();
        out.push(instruction_from_row(
            id,
            SelectedInstructionKind::CopyI64,
            &[src, dst],
            provenance,
            env.copy_row,
        )?);
        return Ok(id);
    }
    if let Some((_, row, vec_class)) = env.copy_128
        && class == vec_class
    {
        let id = alloc_inst_id();
        out.push(instruction_from_row(
            id,
            SelectedInstructionKind::PackedCopy128Reg,
            &[src, dst],
            provenance,
            row,
        )?);
        return Ok(id);
    }
    if let Some((row, kind)) = [
        (env.copy_256, SelectedInstructionKind::PackedCopy256Reg),
        (env.copy_512, SelectedInstructionKind::PackedCopy512Reg),
    ]
    .into_iter()
    .find_map(|(constraint, kind)| {
        let (_, row, vector_class) = constraint?;
        (class == vector_class).then_some((row, kind))
    }) {
        let id = alloc_inst_id();
        out.push(instruction_from_row(
            id,
            kind,
            &[src, dst],
            provenance,
            row,
        )?);
        return Ok(id);
    }
    let (to_bits_row, from_bits_row, format) = float_copy_rows(env, scalar_type, class)
        .ok_or_else(|| StructuralRewriteError::custody_because("unsupported value copy class"))?;
    let to_id = alloc_inst_id();
    let tmp = alloc_gp_scratch(virtual_registers, env.copy_class, to_id, 1);
    let (to_kind, from_kind) = match format {
        IeeeFloatFormat::Binary32 => (
            SelectedInstructionKind::Float32ToBits,
            SelectedInstructionKind::BitsToFloat32,
        ),
        IeeeFloatFormat::Binary64 => (
            SelectedInstructionKind::Float64ToBits,
            SelectedInstructionKind::BitsToFloat64,
        ),
    };
    out.push(instruction_from_row(
        to_id,
        to_kind,
        &[src, tmp],
        provenance.clone(),
        to_bits_row,
    )?);
    // The pair transports one argument. Both steps name the same subjects,
    // but only the first step settles the call's logical work.
    let mut provenance = provenance;
    provenance.clear_work();
    let from_id = alloc_inst_id();
    out.push(instruction_from_row(
        from_id,
        from_kind,
        &[tmp, dst],
        provenance,
        from_bits_row,
    )?);
    Ok(from_id)
}

pub(super) fn validate_copy_row(
    row: &RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
) -> Result<RegisterClassId, StructuralRewriteError> {
    if row.operands.len() != 2
        || row.operands[0].access != RegisterOperandAccess::Use
        || row.operands[1].access != RegisterOperandAccess::Def
        || row.operands[0].class != row.operands[1].class
    {
        return Err(StructuralRewriteError::MissingConstraint(key));
    }
    Ok(row.operands[0].class)
}

pub(super) fn validate_jump_row(
    row: &RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
) -> Result<(), StructuralRewriteError> {
    if !row.operands.is_empty() {
        return Err(StructuralRewriteError::MissingConstraint(key));
    }
    Ok(())
}

pub(super) fn call_target_at(instruction: &SelectedInstruction) -> Option<SelectedCallTarget> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted body-call target recognizer (excludes TailCall terminators); non-call kinds return None.
    match instruction.kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target } => Some(target),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct ParamCopySpec {
    caller_arg: VirtualRegisterId,
    callee_param: VirtualRegisterId,
    new_origin: ParamOriginKind,
}

#[derive(Clone, Copy)]
enum ParamOriginKind {
    ResultAddress,
    EntryParameter {
        source_value: semantic_vocabulary::ValueId,
    },
    AbiTransport {
        place: semantic_vocabulary::PlaceId,
        byte_offset: u32,
    },
}

struct MultiPredJoinSpec {
    callee_block_idx: usize,
    params: Vec<(
        VirtualRegisterId,
        LocalStorageSlotId,
        semantic_vocabulary::ValueId,
    )>,
}

struct EdgeTransferSpec {
    src_callee_block_idx: usize,
    succ_idx: usize,
    target_callee_block_idx: usize,
    is_multi_pred_target: bool,
    transfers: Vec<(VirtualRegisterId, VirtualRegisterId)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CallSitePosition {
    Body(usize),
    TailCall,
}

struct DemotedTailCallSpec {
    kind: SelectedInstructionKind,
    constraint_key: register_model::RegisterConstraintKey,
    def_operand: Option<SelectedOperand>,
}

struct InlinedPlan {
    call_op: OperationId,
    legalized_record: InlinedCalleeRecord,
    caller_src_block: BlockId,
    /// Present when inlining a `SelectedTerminator::TailCall` site: cloned callee
    /// `Return` and `TailCall` terminators stay as exits carrying this return edge
    /// rather than branching to a continuation block.
    tail_return_edge: Option<semantic_vocabulary::EdgeId>,
    slot_map: FlatIdMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: Vec<SelectedOutgoingArgumentSlot>,
    outgoing_map: FlatIdMap<OutgoingArgumentSlotId, LocalStorageSlotId>,
    callee_outgoing_map: FlatIdMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
    reg_map: FlatIdMap<VirtualRegisterId, VirtualRegisterId>,
    arg_copies: Vec<ParamCopySpec>,
    /// Copies from each callee return block's return registers into the call's result registers.
    ret_copies: ReturnCopyRanges,
    /// Non-tail call specs for callee `TailCall` terminators demoted at a body call site.
    demoted_tail_calls: Vec<Option<DemotedTailCallSpec>>,
    multi_pred_joins: Vec<MultiPredJoinSpec>,
    multi_pred_param_slots: FlatIdMap<VirtualRegisterId, LocalStorageSlotId>,
    edge_transfers: Vec<EdgeTransferSpec>,
    extra_inlined_slots: Vec<(LocalStorageSlotId, SelectedLocalStorageSlot)>,
    call_work_provenance: Option<SelectedInstructionProvenance>,
    tail_exit_work: Vec<operation_evidence::provenance::WorkSettlement>,
}

#[cfg(test)]
pub(super) fn try_inline_call_site(
    caller: &mut SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    callee_call_count: usize,
    next_call_site: &mut u32,
    env: &InlineEnv<'_>,
) -> Result<bool, StructuralRewriteError> {
    let mut growth = CallerGrowth {
        next_call_site: *next_call_site,
        ..Default::default()
    };
    let result = try_inline_call_site_with_record(
        caller,
        callee,
        caller_block_idx,
        site,
        &CalleeCost::new(callee_call_count),
        &mut growth,
        env,
    )?;
    *next_call_site = growth.next_call_site;
    Ok(result.is_some())
}

// The caller still contains unpromoted copies until the traversal finishes.
// Carry forward only the estimated savings of accepted sites. Charge all
// argument transfers, joins and other caller-side expansion at actual size.
#[derive(Default)]
pub(super) struct CallerGrowth {
    next_call_site: u32,
    saved_instructions: usize,
    saved_local_bytes: u64,
    next_inst_id: u32,
    raw_instructions: usize,
    raw_local_bytes: u64,
    has_outgoing_inst: bool,
    has_outgoing_mem: bool,
    initialized: bool,
}

impl CallerGrowth {
    pub(super) fn for_caller(caller: &SelectedFunction, next_call_site: u32) -> Self {
        let mut next_inst_id = 0u32;
        let mut raw_instructions = 0usize;
        let mut has_outgoing_inst = false;
        for block in &caller.blocks {
            raw_instructions += block.instructions.len() + 1;
            for inst in &block.instructions {
                if inst.id.0 >= next_inst_id {
                    next_inst_id = inst.id.0.saturating_add(1);
                }
                if !has_outgoing_inst
                    && matches!(
                        frame_slot_and_offset(&inst.kind),
                        Some((FrameStorageSlotId::Outgoing(_), _, _))
                    )
                {
                    has_outgoing_inst = true;
                }
            }
            let term = terminator_instruction(&block.terminator);
            if term.id.0 >= next_inst_id {
                next_inst_id = term.id.0.saturating_add(1);
            }
            if !has_outgoing_inst
                && matches!(
                    frame_slot_and_offset(&term.kind),
                    Some((FrameStorageSlotId::Outgoing(_), _, _))
                )
            {
                has_outgoing_inst = true;
            }
        }
        let has_outgoing_mem = caller.memory_accesses.iter().any(|access| {
            matches!(
                access.role,
                SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. }
            )
        });
        Self {
            next_call_site,
            saved_instructions: 0,
            saved_local_bytes: 0,
            next_inst_id,
            raw_instructions,
            raw_local_bytes: local_bytes(caller),
            has_outgoing_inst,
            has_outgoing_mem,
            initialized: true,
        }
    }
}

pub(super) fn try_inline_call_site_with_record(
    caller: &mut SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    cost: &CalleeCost,
    growth: &mut CallerGrowth,
    env: &InlineEnv<'_>,
) -> Result<Option<InlinedCalleeRecord>, StructuralRewriteError> {
    if !growth.initialized {
        let next_call_site = growth.next_call_site;
        let saved_instructions = growth.saved_instructions;
        let saved_local_bytes = growth.saved_local_bytes;
        *growth = CallerGrowth::for_caller(caller, next_call_site);
        growth.saved_instructions = saved_instructions;
        growth.saved_local_bytes = saved_local_bytes;
    }
    let Some(plan) =
        check_inline_eligibility(caller, callee, caller_block_idx, site, cost, growth, env)
    else {
        return Ok(None);
    };
    let record = plan.legalized_record;

    #[cfg(any(test, feature = "dag-bytes"))]
    let witness = if cfg!(test) || std::env::var_os("OMEGA_DAG_CALLS").is_some() {
        Some(
            copied_calls::Source::capture(caller, caller_block_idx, site)
                .map_err(StructuralRewriteError::custody_because)?,
        )
    } else {
        None
    };

    growth.next_call_site += 1;
    apply_inline(caller, callee, caller_block_idx, site, plan, growth, env)?;
    #[cfg(any(test, feature = "dag-bytes"))]
    if let Some(witness) = witness {
        witness
            .check(caller, callee, env.environment)
            .map_err(StructuralRewriteError::custody_because)?;
    }
    Ok(Some(record))
}

fn packed_cost_fits(cost: usize, sites: usize) -> bool {
    cost <= SIMD_LEAF_INSTRUCTIONS && cost.saturating_mul(sites.max(1)) <= SIMD_LEAF_MAX_GROWTH
}

// Straight-line SIMD wrappers can carry many copies between nested
// assembly helpers. Promotion and register coalescing can remove these,
// but keep at least half the original cost even for a copy-only body.
fn packed_literal_fits(callee: &SelectedFunction, instructions: usize, sites: usize) -> bool {
    let fits = |cost| packed_cost_fits(cost, sites);
    if callee.blocks.len() > SMALL_LEAF_CALLEE_BLOCKS {
        return false;
    }
    if fits(instructions) {
        return true;
    }
    if callee.blocks.len() != 1 || instructions > SMALL_LEAF_CALLEE_INSTRUCTIONS {
        return false;
    }
    let mut copies = 0;
    let mut setup = 0;
    for inst in callee.instructions() {
        if matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::PackedCopy128Reg
        ) {
            copies += 1;
        } else if matches!(
            inst.kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(_),
                ..
            } | SelectedInstructionKind::PackedMaterializeZero
        ) {
            setup += 1;
        }
    }
    let cost = instructions.saturating_sub(copies.min(instructions / 2));
    if fits(cost) {
        return true;
    }
    // Promotion can also remove local addresses and zero initializers for
    // temporary vectors. Limit this extra credit to small bodies and never
    // discount more setup than copies or more than one sixth of the body.
    instructions <= SIMD_LEAF_INSTRUCTIONS
        && fits(cost.saturating_sub(setup.min(copies).min(instructions / 6)))
}

fn local_bytes(function: &SelectedFunction) -> u64 {
    function
        .local_storage_slots
        .iter()
        .fold(0u64, |bytes, slot| {
            bytes.saturating_add(u64::from(slot.byte_size))
        })
}

#[derive(Clone, Copy)]
struct InlineFootprint {
    raw_instructions: usize,
    raw_local_bytes: u64,
    instructions: usize,
    local_bytes: u64,
    large_local_bytes: u64,
    packed: bool,
    has_byte_literal: bool,
    fits_simd_budget: bool,
}

// Bottom-up traversal finishes each nonrecursive callee before visiting its
// callers. Cache both successful measurements and refusals for this traversal.
#[derive(Clone)]
pub(super) struct CalleeCost {
    sites: usize,
    estimate: std::sync::OnceLock<Option<InlineFootprint>>,
}

impl CalleeCost {
    pub(super) fn new(sites: usize) -> Self {
        Self {
            sites,
            estimate: std::sync::OnceLock::new(),
        }
    }

    fn footprint(
        &self,
        callee: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<InlineFootprint> {
        *self.estimate.get_or_init(|| {
            use crate::selected_rewrites::vector_promotion::{
                function_has_packed_op, promote_packed_functions,
            };

            if callee.blocks.len() > MAX_INLINED_CALLEE_BLOCKS {
                return None;
            }
            let raw_instructions = total_instructions(callee);
            if raw_instructions > MAX_PROMOTION_INPUT_INSTRUCTIONS {
                return None;
            }
            let raw_local_bytes = local_bytes(callee);
            if raw_local_bytes > MAX_PROMOTION_INPUT_LOCAL_BYTES {
                return None;
            }
            let packed = function_has_packed_op(callee);
            let mut promoted;
            let body = if packed
                && callee.calls.is_empty()
                && callee.blocks.len() <= SMALL_LEAF_CALLEE_BLOCKS
                && callee
                    .local_storage_slots
                    .iter()
                    .any(|slot| matches!(slot.byte_size, 16 | 32 | 64))
            {
                // Only price the clone. Actual promotion rechecks escapes with
                // the caller's argument bindings after the original is copied.
                promoted = callee.clone();
                promote_packed_functions(std::slice::from_mut(&mut promoted), None, environment)
                    .ok()?;
                &promoted
            } else {
                callee
            };
            let instructions = total_instructions(body);
            if instructions > MAX_INLINED_CALLEE_INSTRUCTIONS {
                return None;
            }
            Some(InlineFootprint {
                raw_instructions,
                raw_local_bytes,
                instructions,
                local_bytes: local_bytes(body),
                large_local_bytes: body
                    .local_storage_slots
                    .iter()
                    .filter(|slot| slot.byte_size > 64)
                    .map(|slot| u64::from(slot.byte_size))
                    .sum(),
                packed,
                has_byte_literal: callee_has_byte_literal(callee),
                fits_simd_budget: if packed {
                    packed_literal_fits(body, instructions, self.sites)
                } else {
                    body.blocks.len() <= SMALL_LEAF_CALLEE_BLOCKS
                        && packed_cost_fits(instructions, self.sites)
                },
            })
        })
    }
}

fn callee_has_byte_literal(callee: &SelectedFunction) -> bool {
    callee.instructions().any(|inst| {
        matches!(
            inst.kind,
            SelectedInstructionKind::ImageAddress {
                reference: SelectedImageAddressReference::ByteLiteral { .. }
                    | SelectedImageAddressReference::InlinedByteLiteral { .. },
            }
        )
    })
}

fn compute_callee_cycles(
    callee: &SelectedFunction,
    index_by_id: &StampMap<usize>,
) -> Option<(Vec<usize>, Vec<bool>)> {
    const UNVISITED: usize = usize::MAX;
    let n = callee.blocks.len();
    if n == 1 {
        let single_id = callee.blocks[0].id;
        let mut self_edges = 0usize;
        for succ in terminator_successors(&callee.blocks[0].terminator) {
            if succ.block != single_id {
                return None;
            }
            self_edges += 1;
        }
        return Some((vec![self_edges], vec![self_edges > 0]));
    }
    let mut pred_counts = vec![0usize; n];
    let mut edge_offsets = Vec::with_capacity(n + 1);
    edge_offsets.push(0);
    let mut edge_targets = Vec::with_capacity(n.saturating_mul(2));
    let mut has_self_loop = vec![false; n];
    let mut seen_stamp = vec![usize::MAX; n];
    for (src_idx, block) in callee.blocks.iter().enumerate() {
        for succ in terminator_successors(&block.terminator) {
            let &dst_idx = index_by_id.get(succ.block.0)?;
            pred_counts[dst_idx] += 1;
            if dst_idx == src_idx {
                has_self_loop[src_idx] = true;
            } else if seen_stamp[dst_idx] != src_idx {
                seen_stamp[dst_idx] = src_idx;
                edge_targets.push(dst_idx);
            }
        }
        edge_offsets.push(edge_targets.len());
    }
    if edge_targets.is_empty() {
        return Some((pred_counts, has_self_loop));
    }

    struct TarjanState<'a> {
        edge_offsets: &'a [usize],
        edge_targets: &'a [usize],
        next_discovery: usize,
        discovery_index: Vec<usize>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        in_cycle: Vec<bool>,
        has_self_loop: &'a [bool],
    }

    fn strongconnect(v: usize, state: &mut TarjanState<'_>) {
        let v_idx = state.next_discovery;
        state.discovery_index[v] = v_idx;
        state.lowlink[v] = v_idx;
        state.next_discovery += 1;
        state.stack.push(v);
        state.on_stack[v] = true;
        let edge_range = state.edge_offsets[v]..state.edge_offsets[v + 1];
        for edge_pos in edge_range {
            let w = state.edge_targets[edge_pos];
            let w_discovery = state.discovery_index[w];
            if w_discovery == UNVISITED {
                strongconnect(w, state);
                state.lowlink[v] = state.lowlink[v].min(state.lowlink[w]);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(w_discovery);
            }
        }
        if state.lowlink[v] == v_idx {
            let mut scc_start = state.stack.len();
            while scc_start > 0 {
                scc_start -= 1;
                let w = state.stack[scc_start];
                state.on_stack[w] = false;
                if w == v {
                    break;
                }
            }
            let scc_slice = &state.stack[scc_start..];
            if scc_slice.len() > 1 || (scc_slice.len() == 1 && state.has_self_loop[scc_slice[0]]) {
                for &w in scc_slice {
                    state.in_cycle[w] = true;
                }
            }
            state.stack.truncate(scc_start);
        }
    }

    let mut state = TarjanState {
        edge_offsets: &edge_offsets,
        edge_targets: &edge_targets,
        next_discovery: 0,
        discovery_index: vec![UNVISITED; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::with_capacity(n.min(64)),
        in_cycle: vec![false; n],
        has_self_loop: &has_self_loop,
    };
    for v in 0..n {
        if state.discovery_index[v] == UNVISITED {
            strongconnect(v, &mut state);
        }
    }
    Some((pred_counts, state.in_cycle))
}

fn match_incoming_slot(
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    abi_stack_byte_offset: u32,
    byte_offset: u32,
) -> Option<(&SelectedOutgoingArgumentSlot, u32)> {
    let mut matched: Option<(&SelectedOutgoingArgumentSlot, u32)> = None;
    for slot in outgoing_slots {
        if slot.id.role != OutgoingArgumentSlotRole::Argument {
            continue;
        }
        let Some(rel) = abi_stack_byte_offset.checked_sub(slot.abi_stack_byte_offset) else {
            continue;
        };
        if rel < slot.byte_size
            && rel
                .checked_add(byte_offset)
                .is_some_and(|end| end <= slot.byte_size)
        {
            if matched.is_some() {
                return None;
            }
            matched = Some((slot, rel + byte_offset));
        }
    }
    matched
}

fn check_inline_eligibility(
    caller: &SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    cost: &CalleeCost,
    growth: &mut CallerGrowth,
    env: &InlineEnv<'_>,
) -> Option<InlinedPlan> {
    let call_site_id = growth.next_call_site;
    let callee_call_count = cost.sites;
    if !callee.normalized_foreign_calls.is_empty() || !callee.boundary_settlements.is_empty() {
        return None;
    }
    let footprint = cost.footprint(callee, env.environment)?;
    let callee_inst_count = footprint.raw_instructions;
    let is_small_leaf = callee.calls.is_empty()
        && footprint.instructions <= SMALL_LEAF_CALLEE_INSTRUCTIONS
        && callee.blocks.len() <= SMALL_LEAF_CALLEE_BLOCKS;
    let caller_inst_limit = if is_small_leaf {
        MAX_CALLER_INSTRUCTIONS_AFTER_SMALL_LEAF_INLINE
    } else {
        MAX_CALLER_INSTRUCTIONS_AFTER_INLINE
    };
    let raw_caller_instructions = growth.raw_instructions;
    let raw_caller_local_bytes = growth.raw_local_bytes;
    let caller_instructions = raw_caller_instructions.saturating_sub(growth.saved_instructions);
    let caller_local_bytes = raw_caller_local_bytes.saturating_sub(growth.saved_local_bytes);
    let raw_slot_budget = MAX_RAW_CALLER_LOCAL_BYTES
        .checked_sub(raw_caller_local_bytes)?
        .checked_sub(footprint.raw_local_bytes)?;
    if caller_instructions.checked_add(footprint.instructions)? > caller_inst_limit
        || raw_caller_instructions.checked_add(callee_inst_count)? > MAX_RAW_CALLER_INSTRUCTIONS
        || (callee_call_count > 1 && footprint.large_local_bytes > MAX_REPEATED_INLINE_LOCAL_BYTES)
    {
        return None;
    }
    let site_limit = if callee_call_count > 1 && !footprint.packed {
        MAX_REPEATED_INLINE_LOCAL_BYTES
    } else {
        MAX_INLINED_CALLEE_LOCAL_BYTES
    };
    let new_slot_budget = MAX_CALLER_LOCAL_BYTES_AFTER_INLINE
        .checked_sub(caller_local_bytes)?
        .min(site_limit)
        .checked_sub(footprint.local_bytes)?
        .min(raw_slot_budget);
    if footprint.has_byte_literal {
        let allowed = callee.calls.is_empty()
            && if footprint.packed {
                footprint.fits_simd_budget
            } else {
                let total_growth = footprint
                    .instructions
                    .saturating_mul(callee_call_count.max(1));
                (callee_inst_count <= MULTI_CALLSITE_BYTE_LITERAL_SCALAR_INSTRUCTIONS
                    && callee.blocks.len() <= MULTI_CALLSITE_BYTE_LITERAL_SCALAR_BLOCKS
                    && total_growth <= MULTI_CALLSITE_BYTE_LITERAL_SCALAR_MAX_GROWTH)
                    || (callee.local_storage_slots.is_empty()
                        && callee_inst_count <= LOOP_CALLSITE_BYTE_LITERAL_LEAF_INSTRUCTIONS
                        && callee.blocks.len() <= LOOP_CALLSITE_BYTE_LITERAL_LEAF_BLOCKS
                        && caller_instructions + callee_inst_count
                            <= LOOP_CALLSITE_BYTE_LITERAL_MAX_CALLER_INSTRUCTIONS
                        && block_is_in_caller_loop(caller, caller_block_idx))
            };
        if !allowed {
            return None;
        }
    }

    let caller_block = &caller.blocks[caller_block_idx];
    if matches!(
        caller_block.origin,
        SelectedBlockOrigin::EdgeTransfer { .. } | SelectedBlockOrigin::CaseDispatch { .. }
    ) {
        return None;
    }
    let (call_inst, settlement_index, tail_return_edge) = match site {
        CallSitePosition::Body(call_inst_pos) => {
            if matches!(
                caller_block.terminator,
                SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
            ) {
                return None;
            }
            (
                &caller_block.instructions[call_inst_pos],
                call_inst_pos as u32,
                None,
            )
        }
        CallSitePosition::TailCall => {
            let SelectedTerminator::TailCall {
                instruction,
                psi_return_edge,
            } = &caller_block.terminator
            else {
                return None;
            };
            (
                instruction,
                caller_block.instructions.len() as u32,
                Some(*psi_return_edge),
            )
        }
    };
    if caller.boundary_settlements.iter().any(|settlement| {
        settlement.block == caller_block.id && settlement.instruction_index == settlement_index
    }) {
        return None;
    }

    let contract = caller
        .calls
        .iter()
        .find(|contract| contract.instruction == call_inst.id)?;
    // Keep provider, entry, and suspension calls un-inlined: physical evidence matches boundary
    // calls by exact call site, and inlining a suspension would erase its parent resume point.
    if !matches!(contract.call.source, NativeCallOrigin::Authored)
        || contract.call.suspension_crossing.is_some()
    {
        return None;
    }
    let CallSiteOwner::Operation(call_op) = contract.owner else {
        return None;
    };
    let (legalized_caller, legalized_call_operation) = contract
        .inline_path
        .iter()
        .last()
        .unwrap_or((caller.machine, call_op));
    let legalized_record = InlinedCalleeRecord {
        callee: callee.machine,
        caller: legalized_caller,
        call_operation: legalized_call_operation,
    };
    // Keep calls un-inlined when a foreign call reads their scalar result via a durable home;
    // Stage 09 (`scalar_call_result_producer`) checks that `call_op` stays in `caller.calls`.
    if caller.normalized_foreign_calls.iter().any(|record| {
        record.call.scalar_arguments.iter().any(|argument| {
            matches!(
                argument.source,
                target_vocabulary::TargetUnitScalarArgumentSource::Home(home)
                    if home.defining_operation == call_op
            )
        })
    }) {
        return None;
    }
    // Collect stack-passed outgoing arguments for this call and check all caller uses.
    let call_site = semantic_vocabulary::InvocationSite::Operation(call_op);
    // Guard against inlining a call whose `call_op` is already shared with another remaining
    // call in `caller` (e.g. cloned from a prior non-leaf inline) when either the caller call
    // site or the callee uses stack-passed outgoing slots that would alias on `call_site`.
    let shared_call_op = caller
        .calls
        .iter()
        .any(|other| other.instruction != call_inst.id && other.owner == contract.owner);
    let caller_has_site_outgoing = caller
        .outgoing_arguments
        .iter()
        .any(|slot| slot.id.invocation_site == call_site);
    if shared_call_op && (caller_has_site_outgoing || !callee.outgoing_arguments.is_empty()) {
        return None;
    }
    // Map callee's own outgoing argument slots (from at most one remaining internal call) onto
    // `call_site`, which is freed when `caller`'s outgoing slots for `call_site` are converted to
    // local inlined slots.
    let mut callee_outgoing_map: FlatIdMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId> =
        FlatIdMap::with_capacity(callee.outgoing_arguments.len());
    if !callee.outgoing_arguments.is_empty() {
        let first_site = callee.outgoing_arguments[0].id.invocation_site;
        for slot in &callee.outgoing_arguments {
            if slot.id.invocation_site != first_site {
                return None;
            }
            let remapped = OutgoingArgumentSlotId {
                invocation_site: call_site,
                argument_index: slot.id.argument_index,
                role: slot.id.role,
            };
            if callee_outgoing_map.insert(slot.id, remapped).is_some() {
                return None;
            }
        }
    }
    let outgoing_slots: Vec<SelectedOutgoingArgumentSlot> = caller
        .outgoing_arguments
        .iter()
        .filter(|slot| slot.id.invocation_site == call_site)
        .cloned()
        .collect();
    let mut next_slot_index: u32 = callee.local_storage_slots.len() as u32;
    let mut outgoing_map: FlatIdMap<OutgoingArgumentSlotId, LocalStorageSlotId> =
        FlatIdMap::with_capacity(outgoing_slots.len());
    let mut extra_inlined_slots: Vec<(LocalStorageSlotId, SelectedLocalStorageSlot)> = Vec::new();
    for slot in &outgoing_slots {
        let mapped = LocalStorageSlotId::Inlined {
            call_site: call_site_id,
            slot_index: next_slot_index,
        };
        next_slot_index = next_slot_index.checked_add(1)?;
        outgoing_map.insert(slot.id, mapped);
        extra_inlined_slots.push((
            mapped,
            SelectedLocalStorageSlot {
                id: mapped,
                byte_size: slot.byte_size,
                alignment: slot.alignment,
            },
        ));
    }
    let caller_inst_outgoing_ok = !growth.has_outgoing_inst
        || caller.blocks.iter().all(|block| {
            block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
                .all(|inst| match frame_slot_and_offset(&inst.kind) {
                    Some((FrameStorageSlotId::Outgoing(id), _, _))
                        if id.invocation_site == call_site =>
                    {
                        outgoing_map.contains_key(&id)
                    }
                    _ => true,
                })
        });
    let caller_mem_outgoing_ok = !growth.has_outgoing_mem
        || caller
            .memory_accesses
            .iter()
            .all(|access| match access.role {
                SelectedMemoryAccessRole::WriteOutgoing { slot }
                | SelectedMemoryAccessRole::AddressOutgoing { slot }
                    if slot.invocation_site == call_site =>
                {
                    outgoing_map.contains_key(&slot)
                }
                SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. }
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
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::WriteLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. } => true,
            });
    if !caller_inst_outgoing_ok || !caller_mem_outgoing_ok {
        return None;
    }

    let split_prov = split_call_site_provenance(call_inst, call_op, tail_return_edge)?;
    let call_work_provenance = split_prov.entry;
    let tail_exit_work = split_prov.tail_exit_work;

    // Index call operands by `fixed_view`.
    let mut call_use_by_view: FlatIdMap<RegisterViewId, &SelectedOperand> = FlatIdMap::new();
    let mut call_defs: Vec<&SelectedOperand> = Vec::new();
    let mut seen_def_views = FlatIdSet::new();
    for operand in &call_inst.operands {
        let view = operand.fixed_view?;
        match operand.access {
            RegisterOperandAccess::Use => {
                if call_use_by_view.insert(view, operand).is_some() {
                    return None;
                }
            }
            RegisterOperandAccess::Def => {
                if !seen_def_views.insert(view) {
                    return None;
                }
                call_defs.push(operand);
            }
            RegisterOperandAccess::UseDef => return None,
        }
    }

    // Callee entry block must be `Source(_)` (rewritten to `Operation` after inlining).
    let callee_entry = callee.block(callee.entry_block)?;
    if !matches!(callee_entry.origin, SelectedBlockOrigin::Source(_)) {
        return None;
    }

    // Check that all callee blocks, instructions, terminators, and edges can be inlined.
    let mut return_block_indices = Vec::new();
    let slot_map: FlatIdMap<LocalStorageSlotId, LocalStorageSlotId> = callee
        .local_storage_slots
        .iter()
        .enumerate()
        .map(|(slot_index, slot)| {
            (
                slot.id,
                LocalStorageSlotId::Inlined {
                    call_site: call_site_id,
                    slot_index: slot_index as u32,
                },
            )
        })
        .collect();

    let mut callee_block_index: StampMap<usize> = StampMap::with_capacity(callee.blocks.len());
    for (idx, block) in callee.blocks.iter().enumerate() {
        callee_block_index.insert(block.id.0, idx);
    }
    let (pred_counts, block_in_cycle) = compute_callee_cycles(callee, &callee_block_index)?;

    let mut callee_inst_ids = StampSet::with_capacity(callee_inst_count + callee.blocks.len());
    let mut callee_body_inst_ids = StampSet::with_capacity(callee_inst_count);
    let mut callee_tail_call_count = 0usize;
    let mut demoted_tail_calls: Vec<Option<DemotedTailCallSpec>> =
        (0..callee.blocks.len()).map(|_| None).collect();
    let mut demoted_tail_call_count = 0usize;
    let mut demoted_tail_call_inst_ids = StampSet::new();
    let allow_demote_tail_calls = tail_return_edge.is_none()
        && callee_inst_count <= SMALL_LEAF_CALLEE_INSTRUCTIONS
        && callee.blocks.len() <= SMALL_LEAF_CALLEE_BLOCKS;
    for (b_idx, block) in callee.blocks.iter().enumerate() {
        for inst in &block.instructions {
            if !instruction_is_inline_safe(inst, &slot_map, &outgoing_slots, &callee_outgoing_map) {
                return None;
            }
            callee_inst_ids.insert(inst.id.0);
            callee_body_inst_ids.insert(inst.id.0);
        }
        let term_inst = terminator_instruction(&block.terminator);
        if !instruction_is_inline_safe(term_inst, &slot_map, &outgoing_slots, &callee_outgoing_map)
        {
            return None;
        }
        callee_inst_ids.insert(term_inst.id.0);
        match &block.terminator {
            SelectedTerminator::Return { .. } => return_block_indices.push(b_idx),
            SelectedTerminator::TailCall { .. } if tail_return_edge.is_some() => {
                callee_tail_call_count += 1;
            }
            SelectedTerminator::TailCall { instruction, .. } if allow_demote_tail_calls => {
                let spec = build_demoted_tail_call_spec(
                    instruction,
                    callee
                        .calls
                        .iter()
                        .find(|contract| contract.instruction == instruction.id)?,
                    callee.machine,
                    &call_inst.kind,
                    &call_defs,
                    env.environment,
                )?;
                demoted_tail_calls[b_idx] = Some(spec);
                demoted_tail_call_count += 1;
                demoted_tail_call_inst_ids.insert(instruction.id.0);
            }
            SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::OperationTrap { .. } => {}
            SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::TailCall { .. } => return None,
        }
    }
    let mut seen_callee_call_insts = if callee.calls.is_empty() {
        StampSet::new()
    } else {
        StampSet::with_capacity(callee.calls.len())
    };
    for callee_call in &callee.calls {
        let allowed_inst = if tail_return_edge.is_some() {
            callee_inst_ids.contains(callee_call.instruction.0)
        } else {
            callee_body_inst_ids.contains(callee_call.instruction.0)
                || demoted_tail_call_inst_ids.contains(callee_call.instruction.0)
        };
        if !seen_callee_call_insts.insert(callee_call.instruction.0)
            || !allowed_inst
            || !matches!(callee_call.call.source, NativeCallOrigin::Authored)
            || callee_call.call.suspension_crossing.is_some()
            || !matches!(
                callee_call.call.target,
                target_vocabulary::NativeCallTarget::Machine(_)
            )
            || !matches!(callee_call.owner, CallSiteOwner::Operation(_))
        {
            return None;
        }
    }
    for block in &callee.blocks {
        for inst in &block.instructions {
            if inst.kind.call_target().is_some()
                && (callee.calls.is_empty() || !seen_callee_call_insts.contains(inst.id.0))
            {
                return None;
            }
        }
        let term_inst = terminator_instruction(&block.terminator);
        if term_inst.kind.call_target().is_some()
            && (callee.calls.is_empty() || !seen_callee_call_insts.contains(term_inst.id.0))
        {
            return None;
        }
    }
    for access in &callee.memory_accesses {
        if !callee_inst_ids.contains(access.instruction.0) {
            return None;
        }
        match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot }
                if !slot_map.contains_key(&slot) =>
            {
                return None;
            }
            SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot }
                if !callee_outgoing_map.contains_key(&slot) =>
            {
                return None;
            }
            SelectedMemoryAccessRole::ReadLocal { .. }
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. }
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
            | SelectedMemoryAccessRole::WriteBackingSpan => {}
        }
    }

    // Collect and validate callee BlockParameters and incoming edge transfers
    // using a sparse flat sorted `(block_index, reg_index)` table (zero allocs when empty).
    let mut block_param_entries: Vec<(usize, usize)> = Vec::new();
    for (r_idx, reg) in callee.virtual_registers.iter().enumerate() {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = reg.origin {
            let &b_idx = callee_block_index.get(block.0)?;
            block_param_entries.push((b_idx, r_idx));
        }
    }
    if block_param_entries.len() > 1 && !block_param_entries.is_sorted() {
        block_param_entries.sort_unstable();
    }
    let block_params_for = |target_block_idx: usize| -> &[(usize, usize)] {
        if block_param_entries.is_empty() {
            return &[];
        }
        let start = block_param_entries.partition_point(|&(b, _)| b < target_block_idx);
        let mut end = start;
        while end < block_param_entries.len() && block_param_entries[end].0 == target_block_idx {
            end += 1;
        }
        &block_param_entries[start..end]
    };
    let mut multi_pred_joins = Vec::new();
    let mut multi_pred_param_slots = FlatIdMap::new();
    let mut multi_pred_candidates = Vec::new();
    let mut param_cursor = 0usize;
    while param_cursor < block_param_entries.len() {
        let b_idx = block_param_entries[param_cursor].0;
        let group_start = param_cursor;
        while param_cursor < block_param_entries.len()
            && block_param_entries[param_cursor].0 == b_idx
        {
            param_cursor += 1;
        }
        let param_indices = &block_param_entries[group_start..param_cursor];
        if callee.blocks[b_idx].id == callee.entry_block
            || pred_counts[b_idx] == 0
            || (block_in_cycle[b_idx]
                && (callee_inst_count > SMALL_LEAF_CALLEE_INSTRUCTIONS
                    || callee.blocks.len() > SMALL_LEAF_CALLEE_BLOCKS
                    || footprint.packed))
        {
            return None;
        }
        if pred_counts[b_idx] > 1 {
            // Decided once the incoming edges are known (below).
            multi_pred_candidates.push(b_idx);
        } else {
            for &(_, r_idx) in param_indices {
                let reg = &callee.virtual_registers[r_idx];
                if !can_copy_value(env, reg.scalar_type, reg.class) {
                    return None;
                }
            }
        }
    }

    let mut edge_transfers = Vec::new();
    let mut case_payload_targets: FlatIdSet<usize> = FlatIdSet::new();
    let mut seen_params = StampSet::new();
    for (src_b_idx, block) in callee.blocks.iter().enumerate() {
        for (succ_idx, succ) in terminator_successors(&block.terminator).iter().enumerate() {
            let &target_idx = callee_block_index.get(succ.block.0)?;
            let mut transfers: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
            seen_params.clear();
            let mut seen_param_count = 0usize;
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if !seen_params.insert(parameter.0) {
                        return None;
                    }
                    seen_param_count += 1;
                    transfers.push((argument, parameter));
                }
            }
            if let Some(case_edge) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Local { slot } = case_edge.source
                    && !slot_map.contains_key(&slot)
                {
                    return None;
                }
                for payload in &case_edge.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Unmaterialized { .. } => return None,
                        SelectedCasePayloadTransport::Unused => {}
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if !seen_params.insert(parameter.0) {
                                return None;
                            }
                            seen_param_count += 1;
                            case_payload_targets.insert(target_idx);
                            transfers.push((argument, parameter));
                        }
                    }
                }
            }
            let target_params = block_params_for(target_idx);
            if seen_param_count != target_params.len() {
                return None;
            }
            for &(argument, parameter) in &transfers {
                if !target_params
                    .iter()
                    .any(|&(_, r_idx)| callee.virtual_registers[r_idx].id == parameter)
                {
                    return None;
                }
                let arg_reg = callee.virtual_registers.get(argument.0 as usize)?;
                let param_reg = callee.virtual_registers.get(parameter.0 as usize)?;
                if arg_reg.class != param_reg.class
                    || !can_copy_value(env, param_reg.scalar_type, param_reg.class)
                {
                    return None;
                }
            }
            if !transfers.is_empty() {
                edge_transfers.push(EdgeTransferSpec {
                    src_callee_block_idx: src_b_idx,
                    succ_idx,
                    target_callee_block_idx: target_idx,
                    is_multi_pred_target: pred_counts[target_idx] > 1,
                    transfers,
                });
            }
        }
    }

    // A multi-predecessor join fed only by register bindings becomes a
    // shared-destination register: every incoming edge copies into the one
    // mapped parameter register, exactly as return blocks copy into the call
    // results. Only joins fed by structural-case payloads keep a private
    // 8-byte frame slot, which costs a store on every incoming edge and a
    // dependent reload at the join.
    for b_idx in multi_pred_candidates {
        let param_indices = block_params_for(b_idx);
        if !case_payload_targets.contains(&b_idx) {
            for &(_, r_idx) in param_indices {
                let reg = &callee.virtual_registers[r_idx];
                if !can_copy_value(env, reg.scalar_type, reg.class) {
                    return None;
                }
            }
            for edge in edge_transfers
                .iter_mut()
                .filter(|edge| edge.target_callee_block_idx == b_idx)
            {
                edge.is_multi_pred_target = false;
            }
            continue;
        }
        if block_in_cycle[b_idx] {
            // Never spill a loop-header BlockParameter to a frame slot.
            return None;
        }
        env.frame_address_row?;
        env.load64_row?;
        env.store_row?;
        {
            let mut params = Vec::with_capacity(param_indices.len());
            for &(_, r_idx) in param_indices {
                let reg = &callee.virtual_registers[r_idx];
                if reg.class != env.copy_class {
                    return None;
                }
                let VirtualRegisterOrigin::BlockParameter { source_value, .. } = reg.origin else {
                    return None;
                };
                let slot_id = LocalStorageSlotId::Inlined {
                    call_site: call_site_id,
                    slot_index: next_slot_index,
                };
                next_slot_index = next_slot_index.checked_add(1)?;
                extra_inlined_slots.push((
                    slot_id,
                    SelectedLocalStorageSlot {
                        id: slot_id,
                        byte_size: 8,
                        alignment: 8,
                    },
                ));
                multi_pred_param_slots.insert(reg.id, slot_id);
                params.push((reg.id, slot_id, source_value));
            }
            multi_pred_joins.push(MultiPredJoinSpec {
                callee_block_idx: b_idx,
                params,
            });
        }
    }

    if tail_return_edge.is_some() {
        if (return_block_indices.is_empty() && callee_tail_call_count == 0) || !call_defs.is_empty()
        {
            return None;
        }
    } else if return_block_indices.is_empty() && demoted_tail_call_count == 0 {
        return None;
    }
    // Match return registers by `fixed_view`; each return block copies into the call results.
    let mut ret_copies = if tail_return_edge.is_none() && !call_defs.is_empty() {
        ReturnCopyRanges::with_block_count(
            callee.blocks.len(),
            return_block_indices.len().saturating_mul(call_defs.len()),
        )
    } else {
        ReturnCopyRanges::empty()
    };
    if tail_return_edge.is_none() && !call_defs.is_empty() {
        for &return_block in &return_block_indices {
            let ret_inst = terminator_instruction(&callee.blocks[return_block].terminator);
            let mut ret_uses: FlatIdMap<RegisterViewId, &SelectedOperand> = FlatIdMap::new();
            for op in &ret_inst.operands {
                if op.access == RegisterOperandAccess::Use {
                    let view = op.fixed_view?;
                    if ret_uses.insert(view, op).is_some() {
                        return None;
                    }
                }
            }
            let start = ret_copies.begin_block();
            for call_def in &call_defs {
                let caller_def_reg = caller
                    .virtual_registers
                    .get(call_def.virtual_register.0 as usize)?;
                if !can_copy_value(env, caller_def_reg.scalar_type, call_def.class) {
                    return None;
                }
                let view = call_def.fixed_view?;
                let ret_op = ret_uses.get(&view)?;
                if ret_op.class != call_def.class {
                    return None;
                }
                ret_copies.push_pair(ret_op.virtual_register, call_def.virtual_register);
            }
            ret_copies.finish_block(return_block, start);
        }
    }

    // Match entry parameter registers and verify all entry-fixed registers are accounted for.
    let mut arg_copies = Vec::new();
    let mut used_param_views = FlatIdSet::new();
    for reg in &callee.virtual_registers {
        if matches!(reg.origin, VirtualRegisterOrigin::ActivationOwner) {
            return None;
        }
        let is_entry_origin = matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
        );
        if reg.entry_fixed_view.is_some() || is_entry_origin {
            let view = reg.entry_fixed_view?;
            if !can_copy_value(env, reg.scalar_type, reg.class) || !used_param_views.insert(view) {
                return None;
            }
            let caller_arg_op = call_use_by_view.get(&view)?;
            if caller_arg_op.class != reg.class {
                return None;
            }
            let new_origin = match reg.origin {
                VirtualRegisterOrigin::EntryParameter { source_value, .. } => {
                    ParamOriginKind::EntryParameter { source_value }
                }
                VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                    ParamOriginKind::AbiTransport {
                        place,
                        byte_offset: 0,
                    }
                }
                VirtualRegisterOrigin::AbiTransport {
                    place, byte_offset, ..
                } => ParamOriginKind::AbiTransport { place, byte_offset },
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                } => ParamOriginKind::ResultAddress,
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => return None,
            };
            arg_copies.push(ParamCopySpec {
                caller_arg: caller_arg_op.virtual_register,
                callee_param: reg.id,
                new_origin,
            });
        }
    }

    if call_work_provenance.is_some()
        && arg_copies.is_empty()
        && demoted_tail_call_count == 0
        && callee.blocks.iter().all(|b| b.instructions.is_empty())
    {
        return None;
    }

    // Stack arguments and join parameters become private slots in the caller too.
    extra_inlined_slots
        .iter()
        .try_fold(new_slot_budget, |remaining, (_, slot)| {
            remaining.checked_sub(u64::from(slot.byte_size))
        })?;

    growth.saved_instructions += callee_inst_count.saturating_sub(footprint.instructions);
    growth.saved_local_bytes += footprint
        .raw_local_bytes
        .saturating_sub(footprint.local_bytes);
    Some(InlinedPlan {
        call_op,
        legalized_record,
        caller_src_block: caller_block.source_block(),
        tail_return_edge,
        slot_map,
        outgoing_slots,
        outgoing_map,
        callee_outgoing_map,
        reg_map: FlatIdMap::with_capacity(callee.virtual_registers.len()),
        arg_copies,
        ret_copies,
        demoted_tail_calls,
        multi_pred_joins,
        multi_pred_param_slots,
        edge_transfers,
        extra_inlined_slots,
        call_work_provenance,
        tail_exit_work,
    })
}

fn build_demoted_tail_call_spec(
    tail_inst: &SelectedInstruction,
    contract: &selected_instructions::SelectedCallContract,
    callee_machine: MachineId,
    caller_call_kind: &SelectedInstructionKind,
    call_defs: &[&SelectedOperand],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<DemotedTailCallSpec> {
    let SelectedInstructionKind::TailCall {
        target: target @ SelectedCallTarget::Machine(target_machine),
    } = tail_inst.kind
    else {
        return None;
    };
    if target_machine == callee_machine {
        return None;
    }
    if tail_inst
        .operands
        .iter()
        .any(|op| op.access != RegisterOperandAccess::Use || op.fixed_view.is_none())
    {
        return None;
    }
    let keys = environment.call_keys(contract.call.call_plan.policy, true)?;
    let (demoted_kind, def_operand, constraint_key) =
        if matches!(caller_call_kind, SelectedInstructionKind::CallUnit { .. })
            && call_defs.is_empty()
        {
            let mut matches = keys
                .call_unit
                .iter()
                .chain(&keys.call_unit_mixed)
                .filter(|&&key| {
                    environment.constraint(key).is_some_and(|row| {
                        row.operands.len() == tail_inst.operands.len()
                            && row.operands.iter().zip(&tail_inst.operands).all(
                                |(expected, actual)| {
                                    expected.access == RegisterOperandAccess::Use
                                        && expected.class == actual.class
                                        && expected.fixed_view == actual.fixed_view
                                },
                            )
                    })
                });
            let key = *matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            (SelectedInstructionKind::CallUnit { target }, None, key)
        } else if matches!(caller_call_kind, SelectedInstructionKind::CallScalar { .. })
            && call_defs.len() == 1
        {
            let def_op = *call_defs[0];
            if def_op.access != RegisterOperandAccess::Def || def_op.fixed_view.is_none() {
                return None;
            }
            let expected_len = tail_inst.operands.len() + 1;
            let mut matches = keys.call_scalar.iter().filter(|&&key| {
                environment.constraint(key).is_some_and(|row| {
                    row.operands.len() == expected_len
                        && row.operands[..tail_inst.operands.len()]
                            .iter()
                            .zip(&tail_inst.operands)
                            .all(|(expected, actual)| {
                                expected.access == RegisterOperandAccess::Use
                                    && expected.class == actual.class
                                    && expected.fixed_view == actual.fixed_view
                            })
                        && row.operands[tail_inst.operands.len()].access
                            == RegisterOperandAccess::Def
                        && row.operands[tail_inst.operands.len()].class == def_op.class
                        && row.operands[tail_inst.operands.len()].fixed_view == def_op.fixed_view
                })
            });
            let key = *matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            (
                SelectedInstructionKind::CallScalar { target },
                Some(def_op),
                key,
            )
        } else {
            return None;
        };
    Some(DemotedTailCallSpec {
        kind: demoted_kind,
        constraint_key,
        def_operand,
    })
}

fn instruction_is_inline_safe(
    inst: &SelectedInstruction,
    slot_map: &FlatIdMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    callee_outgoing_map: &FlatIdMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
) -> bool {
    if let Some((slot, byte_offset, allows_incoming)) = frame_slot_and_offset(&inst.kind) {
        return match slot {
            FrameStorageSlotId::Local(local) => slot_map.contains_key(&local),
            FrameStorageSlotId::ActivationBase => true,
            FrameStorageSlotId::Incoming {
                abi_stack_byte_offset,
                ..
            } => {
                allows_incoming
                    && match_incoming_slot(outgoing_slots, abi_stack_byte_offset, byte_offset)
                        .is_some()
            }
            FrameStorageSlotId::Outgoing(id) => callee_outgoing_map.contains_key(&id),
        };
    }
    if matches!(
        inst.kind.slot_ref(),
        Some(selected_instructions::InstructionSlotRef::DedicatedLocal { .. })
    ) {
        return false;
    }
    // All slot-bearing instructions were already validated exhaustively above via
    // `frame_slot_and_offset` and `slot_ref()`. Reject only function-scoped metadata
    // ops (`NormalizedForeignCall` and non-byte-literal `ImageAddress` references).
    // `ByteLiteral` / `InlinedByteLiteral` addresses are rewritten in
    // `remap_callee_instruction` to carry their owning callee `MachineId` so Stage 14
    // resolves the quoted bytes from the original callee's publication facts.
    !matches!(
        inst.kind,
        SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::ImageAddress {
                reference: SelectedImageAddressReference::PrivateFunction { .. }
                    | SelectedImageAddressReference::NativeCodeLayout { .. }
                    | SelectedImageAddressReference::RetainedEntryStorageStart
                    | SelectedImageAddressReference::MachineDescriptor { .. }
            }
    )
}

fn apply_inline(
    caller: &mut SelectedFunction,
    callee: &SelectedFunction,
    caller_block_idx: usize,
    site: CallSitePosition,
    mut plan: InlinedPlan,
    growth: &mut CallerGrowth,
    env: &InlineEnv<'_>,
) -> Result<(), StructuralRewriteError> {
    let call_op = plan.call_op;
    let caller_src_block = plan.caller_src_block;
    let caller_block_id = caller.blocks[caller_block_idx].id;
    let tail_return_edge = plan.tail_return_edge;

    // 1. Add mapped local storage slots, outgoing-arg slots, and multi-pred join slots to caller.
    caller
        .local_storage_slots
        .reserve(callee.local_storage_slots.len() + plan.extra_inlined_slots.len());
    for slot in &callee.local_storage_slots {
        growth.raw_local_bytes = growth
            .raw_local_bytes
            .saturating_add(u64::from(slot.byte_size));
        caller.local_storage_slots.push(SelectedLocalStorageSlot {
            id: plan.slot_map[&slot.id],
            byte_size: slot.byte_size,
            alignment: slot.alignment,
        });
    }
    for (_, slot) in &plan.extra_inlined_slots {
        growth.raw_local_bytes = growth
            .raw_local_bytes
            .saturating_add(u64::from(slot.byte_size));
        caller.local_storage_slots.push(slot.clone());
    }

    // 1b. Rewrite stack-passed outgoing arguments for this call site into local inlined slots.
    if !plan.outgoing_map.is_empty() {
        let call_site = semantic_vocabulary::InvocationSite::Operation(call_op);
        caller
            .outgoing_arguments
            .retain(|slot| slot.id.invocation_site != call_site);
        for block in &mut caller.blocks {
            for inst in
                block
                    .instructions
                    .iter_mut()
                    .chain(std::iter::once(terminator_instruction_mut(
                        &mut block.terminator,
                    )))
            {
                if let Some((slot, _, _)) = frame_slot_and_offset_mut(&mut inst.kind)
                    && let FrameStorageSlotId::Outgoing(out_id) = *slot
                    && let Some(&mapped) = plan.outgoing_map.get(&out_id)
                {
                    *slot = FrameStorageSlotId::Local(mapped);
                }
            }
        }
        for access in &mut caller.memory_accesses {
            match &mut access.role {
                SelectedMemoryAccessRole::WriteOutgoing { slot } => {
                    if let Some(&mapped) = plan.outgoing_map.get(slot) {
                        access.role = SelectedMemoryAccessRole::WriteLocal { slot: mapped };
                    }
                }
                SelectedMemoryAccessRole::AddressOutgoing { slot } => {
                    if let Some(&mapped) = plan.outgoing_map.get(slot) {
                        access.role = SelectedMemoryAccessRole::AddressLocal { slot: mapped };
                    }
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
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
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::WriteLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. } => {}
            }
        }
    }

    // 1c. Clone callee's own outgoing argument slots under the now-free `call_site`.
    for slot in &callee.outgoing_arguments {
        let mut cloned = slot.clone();
        cloned.id = plan.callee_outgoing_map[&slot.id];
        caller.outgoing_arguments.push(cloned);
    }

    // 2. Allocate fresh virtual registers for all callee registers in caller.
    let reg_base = caller.virtual_registers.len() as u32;
    caller
        .virtual_registers
        .reserve(callee.virtual_registers.len());
    let mut param_source_values: FlatIdMap<VirtualRegisterId, semantic_vocabulary::ValueId> =
        FlatIdMap::new();
    for (idx, reg) in callee.virtual_registers.iter().enumerate() {
        let new_id = VirtualRegisterId(reg_base + idx as u32);
        plan.reg_map.insert(reg.id, new_id);
        if let VirtualRegisterOrigin::BlockParameter { source_value, .. } = reg.origin {
            param_source_values.insert(reg.id, source_value);
        }
        let mut cloned = reg.clone();
        cloned.id = new_id;
        cloned.entry_fixed_view = None;
        caller.virtual_registers.push(cloned);
    }

    // Allocate fresh block IDs for cloned callee blocks + continuation block.
    let block_base = caller.blocks.len() as u32;
    let mut block_map: FlatIdMap<SelectedBlockId, SelectedBlockId> =
        FlatIdMap::with_capacity(callee.blocks.len());
    for (idx, block) in callee.blocks.iter().enumerate() {
        block_map.insert(block.id, SelectedBlockId(block_base + idx as u32));
    }
    let cont_block_id = SelectedBlockId(block_base + callee.blocks.len() as u32);
    let cloned_callee_entry = block_map[&callee.entry_block];

    // Pick next temporary instruction ID safely above any currently used ID in caller.
    let mut next_inst_id = growth.next_inst_id;
    let mut alloc_inst_id = || {
        let id = SelectedInstructionId(next_inst_id);
        next_inst_id += 1;
        id
    };

    // 3. Split caller_block at call_inst_pos (or replace its TailCall terminator).
    let (call_inst_id, outer_call_chain, continuation) = match site {
        CallSitePosition::Body(call_inst_pos) => {
            let orig_caller_block = &mut caller.blocks[caller_block_idx];
            let mut tail_instructions = orig_caller_block.instructions.split_off(call_inst_pos);
            let orig_terminator = std::mem::replace(
                &mut orig_caller_block.terminator,
                // Placeholder; replaced right below.
                SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::Jump,
                        constraint: env.jump_row.key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: cloned_callee_entry,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            );
            let call_inst = tail_instructions.remove(0);
            let outer_chain = call_inst.provenance.inlined_call_chain().to_vec();
            (
                call_inst.id,
                outer_chain,
                Some((call_inst_pos, tail_instructions, orig_terminator)),
            )
        }
        CallSitePosition::TailCall => {
            let call_inst = terminator_instruction(&caller.blocks[caller_block_idx].terminator);
            let call_inst_id = call_inst.id;
            let outer_chain = call_inst.provenance.inlined_call_chain().to_vec();
            (call_inst_id, outer_chain, None)
        }
    };
    let legalized_record = plan.legalized_record;

    let op_provenance = || {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![call_op],
                ..Default::default()
            },
        )
    };
    let inlined_op_provenance = || {
        let mut prov = op_provenance();
        attach_inlined_provenance(
            &mut prov,
            &SelectedInstructionProvenance::default(),
            &outer_call_chain,
            legalized_record,
        );
        prov
    };
    let tail_exit_work = plan.tail_exit_work;
    let tail_exit_provenance = |psi_return_edge: semantic_vocabulary::EdgeId| {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![call_op],
                edges: vec![psi_return_edge],
                work: tail_exit_work.clone(),
                ..Default::default()
            },
        )
    };
    let mut work_provenance = plan.call_work_provenance.take();

    // Emit parameter copies at the end of caller_block's prefix.
    let mut arg_copy_insts = Vec::with_capacity(plan.arg_copies.len() * 2);
    for arg in &plan.arg_copies {
        let dst = plan.reg_map[&arg.callee_param];
        let scalar_type = caller.virtual_registers[dst.0 as usize].scalar_type;
        let class = caller.virtual_registers[dst.0 as usize].class;
        let mut prov = work_provenance.take().unwrap_or_else(op_provenance);
        attach_inlined_provenance(
            &mut prov,
            &SelectedInstructionProvenance::default(),
            &outer_call_chain,
            legalized_record,
        );
        let def_id = emit_value_copy(
            env,
            arg.caller_arg,
            dst,
            scalar_type,
            class,
            prov,
            &mut caller.virtual_registers,
            &mut alloc_inst_id,
            &mut arg_copy_insts,
        )?;
        caller.virtual_registers[dst.0 as usize].origin = match arg.new_origin {
            ParamOriginKind::ResultAddress => VirtualRegisterOrigin::InstructionScratch {
                instruction: def_id,
                operand: 1,
            },
            ParamOriginKind::EntryParameter { source_value } => {
                VirtualRegisterOrigin::InstructionResult {
                    instruction: def_id,
                    source_value,
                }
            }
            ParamOriginKind::AbiTransport { place, byte_offset } => {
                VirtualRegisterOrigin::AbiTransport {
                    instruction: def_id,
                    place,
                    byte_offset,
                }
            }
        };
    }
    caller.blocks[caller_block_idx]
        .instructions
        .extend(arg_copy_insts);

    // Leave `work` empty on `OperationContinuation` jumps (`liveness.rs:1770`).
    let entry_jump_inst = instruction_from_row(
        alloc_inst_id(),
        SelectedInstructionKind::Jump,
        &[],
        op_provenance(),
        env.jump_row,
    )?;
    caller.blocks[caller_block_idx].terminator = SelectedTerminator::Jump {
        instruction: entry_jump_inst,
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
            psi_edge: None,
            block: cloned_callee_entry,
            source_target: caller_src_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };

    // 4. Clone and remap callee blocks + instructions + memory accesses.
    let mut inst_map: FlatIdMap<SelectedInstructionId, SelectedInstructionId> = FlatIdMap::new();
    let mut cloned_blocks = Vec::with_capacity(callee.blocks.len() + 1);
    let mut ret_copies = plan.ret_copies;
    let mut demoted_tail_calls = plan.demoted_tail_calls;
    let mut result_defined = false;

    for (callee_block_idx, block) in callee.blocks.iter().enumerate() {
        let new_block_id = block_map[&block.id];
        let mut instructions = Vec::with_capacity(block.instructions.len());
        for inst in &block.instructions {
            let new_id = alloc_inst_id();
            inst_map.insert(inst.id, new_id);
            let prov = work_provenance.take().unwrap_or_else(op_provenance);
            instructions.push(remap_callee_instruction(
                inst,
                new_id,
                prov,
                &outer_call_chain,
                legalized_record,
                &plan.reg_map,
                &plan.slot_map,
                &plan.outgoing_slots,
                &plan.outgoing_map,
                &plan.callee_outgoing_map,
            ));
        }

        let old_term_id = terminator_instruction(&block.terminator).id;
        let new_terminator = match &block.terminator {
            SelectedTerminator::Return { instruction, .. } if tail_return_edge.is_some() => {
                let psi_return_edge = tail_return_edge.unwrap();
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                SelectedTerminator::Return {
                    instruction: remap_callee_instruction(
                        instruction,
                        new_term_id,
                        tail_exit_provenance(psi_return_edge),
                        &outer_call_chain,
                        legalized_record,
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    ),
                    psi_return_edge,
                }
            }
            SelectedTerminator::TailCall { instruction, .. } if tail_return_edge.is_some() => {
                let psi_return_edge = tail_return_edge.unwrap();
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                SelectedTerminator::TailCall {
                    instruction: remap_callee_instruction(
                        instruction,
                        new_term_id,
                        tail_exit_provenance(psi_return_edge),
                        &outer_call_chain,
                        legalized_record,
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    ),
                    psi_return_edge,
                }
            }
            SelectedTerminator::TailCall { instruction, .. } => {
                let spec = demoted_tail_calls[callee_block_idx].take().ok_or_else(|| {
                    StructuralRewriteError::custody_because(
                        "missing demoted tail-call spec during non-tail inlining",
                    )
                })?;
                let row = env.environment.constraint(spec.constraint_key).ok_or(
                    StructuralRewriteError::MissingConstraint(spec.constraint_key),
                )?;
                let new_call_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_call_id);
                let mut operands: Vec<SelectedOperand> = instruction
                    .operands
                    .iter()
                    .map(|op| {
                        let mut cloned = *op;
                        cloned.virtual_register = plan.reg_map[&op.virtual_register];
                        cloned
                    })
                    .collect();
                if let Some(mut def_op) = spec.def_operand {
                    def_op.operand = operands.len() as u16;
                    operands.push(def_op);
                }
                let mut call_prov = work_provenance.take().unwrap_or_else(op_provenance);
                attach_inlined_provenance(
                    &mut call_prov,
                    &instruction.provenance,
                    &outer_call_chain,
                    legalized_record,
                );
                instructions.push(SelectedInstruction {
                    id: new_call_id,
                    kind: spec.kind,
                    constraint: row.key,
                    operands,
                    implicit_uses: row.implicit_uses.clone(),
                    implicit_defs: row.implicit_defs.clone(),
                    clobbers: row.clobbers.clone(),
                    provenance: call_prov,
                });
                if let Some(def_op) = spec.def_operand {
                    if !result_defined {
                        remap_origin_instruction(
                            &mut caller.virtual_registers[def_op.virtual_register.0 as usize]
                                .origin,
                            new_call_id,
                        );
                    }
                    result_defined = true;
                }
                let jump_id = alloc_inst_id();
                let jump_inst = instruction_from_row(
                    jump_id,
                    SelectedInstructionKind::Jump,
                    &[],
                    op_provenance(),
                    env.jump_row,
                )?;
                SelectedTerminator::Jump {
                    instruction: jump_inst,
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: cont_block_id,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                }
            }
            SelectedTerminator::Return { instruction, .. } => {
                if let Some(copies) = ret_copies.take_range(callee_block_idx) {
                    for &(callee_ret_src, caller_def_dst) in copies {
                        let mapped_src = plan.reg_map[&callee_ret_src];
                        let scalar_type =
                            caller.virtual_registers[caller_def_dst.0 as usize].scalar_type;
                        let class = caller.virtual_registers[caller_def_dst.0 as usize].class;
                        let def_id = emit_value_copy(
                            env,
                            mapped_src,
                            caller_def_dst,
                            scalar_type,
                            class,
                            op_provenance(),
                            &mut caller.virtual_registers,
                            &mut alloc_inst_id,
                            &mut instructions,
                        )?;
                        // Record the first return block's copy as the register origin.
                        if !result_defined {
                            remap_origin_instruction(
                                &mut caller.virtual_registers[caller_def_dst.0 as usize].origin,
                                def_id,
                            );
                        }
                    }
                    result_defined = true;
                }
                let ret_jump_id = alloc_inst_id();
                inst_map.insert(old_term_id, ret_jump_id);
                let mut ret_jump_prov = op_provenance();
                attach_inlined_provenance(
                    &mut ret_jump_prov,
                    &instruction.provenance,
                    &outer_call_chain,
                    legalized_record,
                );
                let ret_jump_inst = instruction_from_row(
                    ret_jump_id,
                    SelectedInstructionKind::Jump,
                    &[],
                    ret_jump_prov,
                    env.jump_row,
                )?;
                SelectedTerminator::Jump {
                    instruction: ret_jump_inst,
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: cont_block_id,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                }
            }
            other @ (SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }) => {
                let new_term_id = alloc_inst_id();
                inst_map.insert(old_term_id, new_term_id);
                let mut cloned_term = other.clone();
                {
                    let t_inst = terminator_instruction_mut(&mut cloned_term);
                    *t_inst = remap_callee_instruction(
                        t_inst,
                        new_term_id,
                        op_provenance(),
                        &outer_call_chain,
                        legalized_record,
                        &plan.reg_map,
                        &plan.slot_map,
                        &plan.outgoing_slots,
                        &plan.outgoing_map,
                        &plan.callee_outgoing_map,
                    );
                }
                if let SelectedTerminator::OperationTrap { operation, .. } = &mut cloned_term {
                    *operation = call_op;
                }
                for succ in terminator_successors_mut(&mut cloned_term) {
                    succ.role = SelectedSuccessorRole::OperationContinuation { operation: call_op };
                    succ.psi_edge = None;
                    succ.block = block_map[&succ.block];
                    succ.source_target = caller_src_block;
                    succ.bindings.clear();
                    succ.structural_bindings.clear();
                    succ.structural_case = None;
                    succ.work.clear();
                }
                cloned_term
            }
        };

        cloned_blocks.push(SelectedBlock {
            id: new_block_id,
            origin: SelectedBlockOrigin::Operation {
                source: caller_src_block,
                operation: call_op,
            },
            instructions,
            terminator: new_terminator,
        });
    }

    // Continuation block holds caller suffix instructions + original terminator (body calls only).
    let continuation_pos =
        if let Some((call_inst_pos, tail_instructions, orig_terminator)) = continuation {
            cloned_blocks.push(SelectedBlock {
                id: cont_block_id,
                origin: SelectedBlockOrigin::Operation {
                    source: caller_src_block,
                    operation: call_op,
                },
                instructions: tail_instructions,
                terminator: orig_terminator,
            });
            Some(call_inst_pos)
        } else {
            None
        };
    caller.blocks.extend(cloned_blocks);

    // 5. Remap remaining VirtualRegister origins for cloned callee registers.
    for (idx, reg) in callee.virtual_registers.iter().enumerate() {
        let new_id = VirtualRegisterId(reg_base + idx as u32);
        let is_param_copy = plan.arg_copies.iter().any(|arg| arg.callee_param == reg.id);
        if is_param_copy {
            continue;
        }
        let target_reg = &mut caller.virtual_registers[new_id.0 as usize];
        target_reg.origin = match reg.origin {
            VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } => VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_map[&instruction],
                operand,
            },
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            } => VirtualRegisterOrigin::StructuralObservation {
                instruction: inst_map[&instruction],
                place,
                byte_offset,
            },
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction,
                source_value,
            } => VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: inst_map[&instruction],
                source_value,
            },
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register,
            } => VirtualRegisterOrigin::SpillAddress {
                instruction: inst_map[&instruction],
                register: plan.reg_map[&register],
            },
            VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            } => VirtualRegisterOrigin::AbiTransport {
                instruction: inst_map[&instruction],
                place,
                byte_offset,
            },
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                parameter_index,
            } => VirtualRegisterOrigin::BlockParameter {
                source_value,
                block: block_map[&block],
                parameter_index,
            },
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => VirtualRegisterOrigin::InstructionResult {
                instruction: inst_map[&instruction],
                source_value,
            },
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => {
                return Err(StructuralRewriteError::custody_because(
                    "unmatched callee entry parameter escaped eligibility check",
                ));
            }
        };
    }

    // 5b. Materialize callee internal BlockParameter edge transfers.
    for join in &plan.multi_pred_joins {
        let frame_address_row = env.frame_address_row.ok_or_else(|| {
            StructuralRewriteError::custody_because("missing frame_address constraint")
        })?;
        let load64_row = env
            .load64_row
            .ok_or_else(|| StructuralRewriteError::custody_because("missing load64 constraint"))?;
        let mut prefix = Vec::with_capacity(join.params.len() * 2);
        for &(callee_param, slot, source_value) in &join.params {
            let mapped_param = plan.reg_map[&callee_param];
            let fa_id = alloc_inst_id();
            let addr = alloc_gp_scratch(&mut caller.virtual_registers, env.copy_class, fa_id, 0);
            prefix.push(instruction_from_row(
                fa_id,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                &[addr],
                inlined_op_provenance(),
                frame_address_row,
            )?);
            let load_id = alloc_inst_id();
            prefix.push(instruction_from_row(
                load_id,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                &[addr, mapped_param],
                inlined_op_provenance(),
                load64_row,
            )?);
            caller.virtual_registers[mapped_param.0 as usize].origin =
                VirtualRegisterOrigin::InstructionResult {
                    instruction: load_id,
                    source_value,
                };
        }
        let cloned_join_idx = block_base as usize + join.callee_block_idx;
        let existing = std::mem::take(&mut caller.blocks[cloned_join_idx].instructions);
        prefix.extend(existing);
        caller.blocks[cloned_join_idx].instructions = prefix;
    }

    for edge in &plan.edge_transfers {
        let mut edge_insts = Vec::new();
        if edge.is_multi_pred_target {
            let frame_address_row = env.frame_address_row.ok_or_else(|| {
                StructuralRewriteError::custody_because("missing frame_address constraint")
            })?;
            let store_row = env.store_row.ok_or_else(|| {
                StructuralRewriteError::custody_because("missing store constraint")
            })?;
            for &(callee_arg, callee_param) in &edge.transfers {
                let mapped_arg = plan.reg_map[&callee_arg];
                let slot = plan.multi_pred_param_slots[&callee_param];
                let fa_id = alloc_inst_id();
                let addr =
                    alloc_gp_scratch(&mut caller.virtual_registers, env.copy_class, fa_id, 0);
                edge_insts.push(instruction_from_row(
                    fa_id,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    &[addr],
                    inlined_op_provenance(),
                    frame_address_row,
                )?);
                let store_id = alloc_inst_id();
                edge_insts.push(instruction_from_row(
                    store_id,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    &[addr, mapped_arg],
                    inlined_op_provenance(),
                    store_row,
                )?);
            }
        } else {
            // Single-predecessor BlockParameter: resolve any parallel-copy hazards, then copy.
            let dst_set: FlatIdSet<VirtualRegisterId> = edge
                .transfers
                .iter()
                .map(|&(_, param)| plan.reg_map[&param])
                .collect();
            let mut resolved_srcs = Vec::with_capacity(edge.transfers.len());
            for &(callee_arg, callee_param) in &edge.transfers {
                let mapped_arg = plan.reg_map[&callee_arg];
                let mapped_param = plan.reg_map[&callee_param];
                let src = if dst_set.contains(&mapped_arg) && mapped_arg != mapped_param {
                    let scalar_type = caller.virtual_registers[mapped_param.0 as usize].scalar_type;
                    let class = caller.virtual_registers[mapped_param.0 as usize].class;
                    let temp = VirtualRegisterId(caller.virtual_registers.len() as u32);
                    caller.virtual_registers.push(VirtualRegister {
                        id: temp,
                        scalar_type,
                        class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    let def_id = emit_value_copy(
                        env,
                        mapped_arg,
                        temp,
                        scalar_type,
                        class,
                        inlined_op_provenance(),
                        &mut caller.virtual_registers,
                        &mut alloc_inst_id,
                        &mut edge_insts,
                    )?;
                    caller.virtual_registers[temp.0 as usize].origin =
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: def_id,
                            operand: 1,
                        };
                    temp
                } else {
                    mapped_arg
                };
                resolved_srcs.push((src, callee_param, mapped_param));
            }
            for (src, callee_param, mapped_param) in resolved_srcs {
                let scalar_type = caller.virtual_registers[mapped_param.0 as usize].scalar_type;
                let class = caller.virtual_registers[mapped_param.0 as usize].class;
                let source_value = param_source_values[&callee_param];
                let def_id = emit_value_copy(
                    env,
                    src,
                    mapped_param,
                    scalar_type,
                    class,
                    inlined_op_provenance(),
                    &mut caller.virtual_registers,
                    &mut alloc_inst_id,
                    &mut edge_insts,
                )?;
                caller.virtual_registers[mapped_param.0 as usize].origin =
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: def_id,
                        source_value,
                    };
            }
        }

        let pred_block_idx = block_base as usize + edge.src_callee_block_idx;
        if matches!(
            caller.blocks[pred_block_idx].terminator,
            SelectedTerminator::Jump { .. }
        ) {
            caller.blocks[pred_block_idx]
                .instructions
                .extend(edge_insts);
        } else {
            let bridge_id = SelectedBlockId(caller.blocks.len() as u32);
            let target_id = block_map[&callee.blocks[edge.target_callee_block_idx].id];
            let bridge_jump = instruction_from_row(
                alloc_inst_id(),
                SelectedInstructionKind::Jump,
                &[],
                op_provenance(),
                env.jump_row,
            )?;
            caller.blocks.push(SelectedBlock {
                id: bridge_id,
                origin: SelectedBlockOrigin::Operation {
                    source: caller_src_block,
                    operation: call_op,
                },
                instructions: edge_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: bridge_jump,
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::OperationContinuation { operation: call_op },
                        psi_edge: None,
                        block: target_id,
                        source_target: caller_src_block,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            });
            terminator_successors_mut(&mut caller.blocks[pred_block_idx].terminator)
                [edge.succ_idx]
                .block = bridge_id;
        }
    }

    // 6. Update caller calls, memory accesses, and boundary settlements.
    let position = caller
        .calls
        .iter()
        .position(|contract| contract.instruction == call_inst_id)
        .ok_or_else(|| StructuralRewriteError::custody_because("missing inlined call contract"))?;
    let outer = caller.calls.remove(position);
    for nested in &callee.calls {
        let CallSiteOwner::Operation(operation) = nested.owner else {
            return Err(StructuralRewriteError::custody_because(
                "inlined call has no owning operation",
            ));
        };
        caller
            .calls
            .push(selected_instructions::SelectedCallContract {
                instruction: inst_map[&nested.instruction],
                owner: outer.owner,
                inline_path: outer.inline_path.through(
                    callee.machine,
                    operation,
                    &nested.inline_path,
                ),
                call: nested.call.clone(),
                effect: nested.effect,
                ownership: nested.ownership.clone(),
            });
    }
    caller
        .memory_accesses
        .retain(|m| m.instruction != call_inst_id);
    for access in &callee.memory_accesses {
        let mut cloned = access.clone();
        cloned.instruction = inst_map[&access.instruction];
        cloned.origin = SelectedMemoryAccessOrigin::Operation(call_op);
        match &mut cloned.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } => {
                *slot = plan.slot_map[slot];
            }
            SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot } => {
                *slot = plan.callee_outgoing_map[slot];
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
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
            | SelectedMemoryAccessRole::WriteBackingSpan => {}
        }
        caller.memory_accesses.push(cloned);
    }
    if let Some(call_inst_pos) = continuation_pos {
        for settlement in &mut caller.boundary_settlements {
            if settlement.block == caller_block_id
                && settlement.instruction_index > call_inst_pos as u32
            {
                settlement.block = cont_block_id;
                settlement.instruction_index -= call_inst_pos as u32 + 1;
            }
        }
    }

    drop(alloc_inst_id);
    growth.next_inst_id = next_inst_id;
    growth.raw_instructions = total_instructions(caller);
    if !callee.outgoing_arguments.is_empty() {
        growth.has_outgoing_inst = true;
        growth.has_outgoing_mem = true;
    }

    Ok(())
}

fn remap_origin_instruction(origin: &mut VirtualRegisterOrigin, new_inst: SelectedInstructionId) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            *instruction = new_inst;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {}
    }
}

fn attach_inlined_provenance(
    target: &mut SelectedInstructionProvenance,
    callee_provenance: &SelectedInstructionProvenance,
    outer_call_chain: &[InlinedCalleeRecord],
    legalized_record: InlinedCalleeRecord,
) {
    let callee_machine = legalized_record.callee;
    let origin_machine = callee_provenance
        .inlined_machine()
        .unwrap_or(callee_machine);
    target.set_inlined_machine(origin_machine);
    let inner_chain = callee_provenance.inlined_call_chain();
    let mut call_chain = Vec::with_capacity(outer_call_chain.len() + 1 + inner_chain.len());
    call_chain.extend_from_slice(outer_call_chain);
    call_chain.push(legalized_record);
    call_chain.extend_from_slice(inner_chain);
    target.set_inlined_call_chain(call_chain);
    for &obligation in &callee_provenance.obligations {
        target.push_inlined_obligation(callee_machine, obligation);
    }
    target.extend_inlined_obligations(callee_provenance.inlined_obligations().iter().copied());
}

fn remap_callee_instruction(
    inst: &SelectedInstruction,
    new_id: SelectedInstructionId,
    provenance: SelectedInstructionProvenance,
    outer_call_chain: &[InlinedCalleeRecord],
    legalized_record: InlinedCalleeRecord,
    reg_map: &FlatIdMap<VirtualRegisterId, VirtualRegisterId>,
    slot_map: &FlatIdMap<LocalStorageSlotId, LocalStorageSlotId>,
    outgoing_slots: &[SelectedOutgoingArgumentSlot],
    outgoing_map: &FlatIdMap<OutgoingArgumentSlotId, LocalStorageSlotId>,
    callee_outgoing_map: &FlatIdMap<OutgoingArgumentSlotId, OutgoingArgumentSlotId>,
) -> SelectedInstruction {
    let callee_machine = legalized_record.callee;
    let mut cloned = inst.clone();
    cloned.id = new_id;
    cloned.provenance = provenance;
    attach_inlined_provenance(
        &mut cloned.provenance,
        &inst.provenance,
        outer_call_chain,
        legalized_record,
    );
    for op in &mut cloned.operands {
        op.virtual_register = reg_map[&op.virtual_register];
    }
    if let SelectedInstructionKind::ImageAddress { reference } = &mut cloned.kind
        && let SelectedImageAddressReference::ByteLiteral { operation, place } = *reference
    {
        *reference = SelectedImageAddressReference::InlinedByteLiteral {
            owner: callee_machine,
            operation,
            place,
        };
    }
    if let Some((slot, byte_offset, allows_incoming)) = frame_slot_and_offset_mut(&mut cloned.kind)
    {
        match *slot {
            FrameStorageSlotId::Local(local) => {
                *slot = FrameStorageSlotId::Local(slot_map[&local]);
            }
            FrameStorageSlotId::Outgoing(out_id) => {
                *slot = FrameStorageSlotId::Outgoing(callee_outgoing_map[&out_id]);
            }
            FrameStorageSlotId::Incoming {
                abi_stack_byte_offset,
                ..
            } if allows_incoming => {
                if let Some((matched, new_offset)) =
                    match_incoming_slot(outgoing_slots, abi_stack_byte_offset, *byte_offset)
                {
                    *slot = FrameStorageSlotId::Local(outgoing_map[&matched.id]);
                    *byte_offset = new_offset;
                }
            }
            FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. } => {}
        }
    }
    cloned
}

/// Returns `(slot, byte_offset, allows_incoming)` for every selected instruction
/// kind carrying a `FrameStorageSlotId`, delegating to the exhaustive
/// `SelectedInstructionKind::frame_slot_access`.
fn frame_slot_and_offset(
    kind: &SelectedInstructionKind,
) -> Option<(FrameStorageSlotId, u32, bool)> {
    kind.frame_slot_access().map(|access| {
        (
            access.slot,
            access.byte_offset,
            access.access.allows_incoming(),
        )
    })
}

fn frame_slot_and_offset_mut(
    kind: &mut SelectedInstructionKind,
) -> Option<(&mut FrameStorageSlotId, &mut u32, bool)> {
    kind.frame_slot_mut()
        .map(|(slot, byte_offset, access)| (slot, byte_offset, access.allows_incoming()))
}

fn merge_provenance_and_work(
    dst: &mut SelectedInstructionProvenance,
    src_provenance: SelectedInstructionProvenance,
    edge_work: Vec<operation_evidence::provenance::WorkSettlement>,
) {
    let inlined_obligations: Vec<_> = src_provenance.inlined_obligations().to_vec();
    let src = src_provenance.into_data();
    if src.is_empty() && inlined_obligations.is_empty() && edge_work.is_empty() {
        return;
    }
    if !inlined_obligations.is_empty() {
        dst.extend_inlined_obligations(inlined_obligations);
    }
    // Prepend absorbed predecessor operations ahead of `dst`'s own operations so
    // `dst.operations.last()` stays the instruction's owning operation (required
    // by Stage 14 text placement for `TailCall` `CallSiteOwner::Operation` and
    // matching `vector_promotion::cleanup::merge_provenance_into`).
    let mut prefix_ops = Vec::new();
    for op in src.operations {
        if !dst.operations.contains(&op) && !prefix_ops.contains(&op) {
            prefix_ops.push(op);
        }
    }
    for val in src.values {
        if !dst.values.contains(&val) {
            dst.values.push(val);
        }
    }
    for obl in src.obligations {
        if !dst.obligations.contains(&obl) {
            dst.obligations.push(obl);
        }
    }
    let mut edges_changed = !src.edges.is_empty();
    dst.edges.extend(src.edges);
    for w in src.work.into_iter().chain(edge_work) {
        if w.units == 0 {
            continue;
        }
        match w.site {
            operation_evidence::provenance::PsiProvenance::Operation(op) => {
                if !dst.operations.contains(&op) && !prefix_ops.contains(&op) {
                    prefix_ops.push(op);
                }
            }
            operation_evidence::provenance::PsiProvenance::Edge(edge) => {
                if !dst.edges.contains(&edge) {
                    dst.edges.push(edge);
                    edges_changed = true;
                }
            }
        }
        if let Some(existing) = dst.work.iter_mut().find(|item| item.site == w.site) {
            existing.units = existing.units.saturating_add(w.units);
        } else {
            dst.work.push(w);
        }
    }
    if !prefix_ops.is_empty() {
        prefix_ops.extend(std::mem::take(&mut dst.operations));
        dst.operations = prefix_ops;
    }
    if edges_changed {
        dst.edges.sort();
        dst.edges.dedup();
    }
}

mod cfg_cleanup;
pub(crate) use cfg_cleanup::{
    EdgeCopyRows, fold_edge_transfer_chains, merge_single_predecessor_blocks,
    thread_trivial_jump_blocks,
};
use cfg_cleanup::{cancel_float_bit_roundtrips, fold_branchless_float_minmax_diamonds};

/// Flat 2-allocation storage for per-return-block register copy lists,
/// replacing `Vec<Option<Vec<(VirtualRegisterId, VirtualRegisterId)>>>`.
struct ReturnCopyRanges {
    ranges: Vec<(u32, u32)>, // Indexed by callee block index; `Self::NONE` marks non-return or already-taken blocks.
    pairs: Vec<(VirtualRegisterId, VirtualRegisterId)>, // `(callee_ret_src, caller_def_dst)` packed contiguously.
}

impl ReturnCopyRanges {
    const NONE: (u32, u32) = (u32::MAX, u32::MAX);

    fn empty() -> Self {
        Self {
            ranges: Vec::new(),
            pairs: Vec::new(),
        }
    }

    fn with_block_count(block_count: usize, estimated_pairs: usize) -> Self {
        Self {
            ranges: vec![Self::NONE; block_count],
            pairs: Vec::with_capacity(estimated_pairs),
        }
    }

    fn begin_block(&self) -> u32 {
        self.pairs.len() as u32
    }

    fn push_pair(&mut self, src: VirtualRegisterId, dst: VirtualRegisterId) {
        self.pairs.push((src, dst));
    }

    fn finish_block(&mut self, block_idx: usize, start: u32) {
        let end = self.pairs.len() as u32;
        self.ranges[block_idx] = (start, end);
    }

    fn take_range(
        &mut self,
        block_idx: usize,
    ) -> Option<&[(VirtualRegisterId, VirtualRegisterId)]> {
        let range = self.ranges.get_mut(block_idx)?;
        if *range == Self::NONE {
            return None;
        }
        let (start, end) = *range;
        *range = Self::NONE;
        Some(&self.pairs[start as usize..end as usize])
    }
}

#[cfg(test)]
pub(crate) mod tests;

#[cfg(test)]
mod flat_id_table_tests {
    use super::*;

    #[test]
    fn flat_id_map_supports_inline_table_growth_overwrite_and_from_iter() {
        let mut map = FlatIdMap::new();
        assert!(map.is_empty());
        for entry_index in 0u32..48 {
            let key = VirtualRegisterId(entry_index * 3 + 1);
            assert_eq!(map.insert(key, entry_index * 10), None);
            assert!(map.contains_key(&key));
            assert_eq!(map[&key], entry_index * 10);
        }
        assert!(matches!(map, FlatIdMap::Table { .. }));
        assert!(!map.is_empty());
        for entry_index in 0u32..48 {
            let key = VirtualRegisterId(entry_index * 3 + 1);
            assert_eq!(map.insert(key, entry_index * 20), Some(entry_index * 10));
            assert_eq!(map.get(&key), Some(&(entry_index * 20)));
        }

        let collected: FlatIdMap<VirtualRegisterId, u32> = (0u32..40)
            .map(|entry_index| (VirtualRegisterId(entry_index % 25), entry_index))
            .collect();
        assert!(matches!(collected, FlatIdMap::Table { .. }));
        for key_index in 0u32..25 {
            let expected = if key_index + 25 < 40 {
                key_index + 25
            } else {
                key_index
            };
            assert_eq!(
                collected.get(&VirtualRegisterId(key_index)),
                Some(&expected)
            );
        }
    }

    #[test]
    fn flat_id_set_deduplicates_across_inline_and_table_growth() {
        let mut set = FlatIdSet::new();
        for entry_index in 0u32..48 {
            let key = VirtualRegisterId(entry_index * 5 + 2);
            assert!(set.insert(key));
            assert!(!set.insert(key));
            assert!(set.contains(&key));
        }
        assert!(matches!(set, FlatIdSet::Table { .. }));
        assert!(!set.contains(&VirtualRegisterId(9999)));

        let collected: FlatIdSet<usize> = (0usize..50).map(|value| value % 24).collect();
        assert!(matches!(collected, FlatIdSet::Table { .. }));
        for value in 0usize..24 {
            assert!(collected.contains(&value));
        }
        assert!(!collected.contains(&24));
    }

    #[test]
    fn return_copy_ranges_commits_and_takes_once_per_return_block() {
        let mut empty = ReturnCopyRanges::empty();
        assert_eq!(empty.take_range(0), None);

        let mut ranges = ReturnCopyRanges::with_block_count(4, 3);
        let s1 = ranges.begin_block();
        ranges.push_pair(VirtualRegisterId(10), VirtualRegisterId(1));
        ranges.push_pair(VirtualRegisterId(11), VirtualRegisterId(2));
        ranges.finish_block(1, s1);

        let s3 = ranges.begin_block();
        ranges.push_pair(VirtualRegisterId(20), VirtualRegisterId(1));
        ranges.finish_block(3, s3);

        assert_eq!(ranges.take_range(0), None);
        assert_eq!(
            ranges.take_range(1),
            Some(
                &[
                    (VirtualRegisterId(10), VirtualRegisterId(1)),
                    (VirtualRegisterId(11), VirtualRegisterId(2)),
                ][..]
            )
        );
        assert_eq!(ranges.take_range(1), None);
        assert_eq!(ranges.take_range(2), None);
        assert_eq!(
            ranges.take_range(3),
            Some(&[(VirtualRegisterId(20), VirtualRegisterId(1))][..])
        );
        assert_eq!(ranges.take_range(3), None);
        assert_eq!(ranges.take_range(9), None);
    }
}
