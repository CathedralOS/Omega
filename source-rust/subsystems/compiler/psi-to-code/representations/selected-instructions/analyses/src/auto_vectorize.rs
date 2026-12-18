//! Proof-driven auto-vectorization (v1) for canonical counted scalar loops.
//!
//! Transforms plain unit-stride elementwise scalar loops over disjoint slices
//! (`u8`, `i16`/`u16`, `i32`/`u32`, `f32`) into full vectors followed by the
//! original scalar tail. Independent integer maps can process two or four
//! vectors per backedge before single-vector cleanup. Hosted x86 uses scaled
//! element indices and selects 32-byte integer vectors only with guaranteed
//! AVX2. NEON shares a byte offset, or a group counter for mixed widths, and
//! also unrolls independent f32 maps and wrapping word reductions.
//! See [`reduction`] for the scalar recurrence proof.
//! Mixed-width maps count groups from zero. Each base absorbs the
//! starting element once, leaving scales 4, 8 or 16.
//! A widening map can accumulate the old destination at the exact same
//! index and width. Other input places must be disjoint.
//!
//! Every transformation is strictly fail-closed on four Stage-03 proof
//! guarantees:
//! 1. **Disjointness / non-aliasing:** Reductions have no output stores and
//!    can read overlapping inputs. A map's single written slice (`dst`) is a
//!    Stage-03 exclusive parameter. Inputs use distinct places, indexed
//!    fields proved disjoint for the full fixed trip range, or the same
//!    destination element read before its widening-map store.
//! 2. **Proved bounds:** Every load and store in the loop body is a unit-stride
//!    `slice[i]` access with zero inner-loop bounds traps, guarded by the
//!    overflow-free vector condition `i < n && (n - i) >= VL`.
//! 3. **Pure vectorizable element ops:** Every element computation is a pure
//!    DAG of 128-bit encodable elementwise ops (`u8` add/sub/and/or/xor,
//!    `i16`/`u16` add/sub/mul/and/or/xor, `i32`/`u32` add/sub/mul/and/or/xor,
//!    `f32` nearest-even add/sub/mul). Wrapping and bitwise operations
//!    can share one broadcast across all vector bodies. NEON supports the
//!    same reuse for f32 without changing operand order or fusing operations.
//!    Simplified signed subword conversions use two shifts per i32 vector.
//! 4. **No side effects / calls / traps:** The loop body contains zero calls,
//!    traps, atomics, barriers, work settlements, or loop-carried values other
//!    than the unit-stride induction variable and a proved modular sum.

use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    FrameStorageSlotId, IeeeFloatArithmeticOperation, LocalStorageSlotId, SelectedBlock,
    SelectedBlockId, SelectedBlockOrigin, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedInstructionProvenanceData, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedSelectionConstraints, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType,
};
use terminal_psi::StructuralAccess;

mod absolute_difference;
#[cfg(test)]
mod narrow_integer_tests;
mod reduction;
mod saturating;
mod unroll;
mod widening;
mod x86;

/// Dense bitset indexed by `VirtualRegisterId`.
struct VregSet(Vec<bool>);

impl VregSet {
    fn new(len: usize) -> Self {
        Self(vec![false; len])
    }
    fn insert(&mut self, id: VirtualRegisterId) {
        if let Some(slot) = self.0.get_mut(id.0 as usize) {
            *slot = true;
        }
    }
    fn contains(&self, id: &VirtualRegisterId) -> bool {
        self.0.get(id.0 as usize).copied().unwrap_or(false)
    }
}

/// Dense flat table indexed by `VirtualRegisterId`.
struct VregTable<T>(Vec<Option<T>>);

impl<T: Copy> VregTable<T> {
    fn new(len: usize) -> Self {
        Self(vec![None; len])
    }
    fn insert(&mut self, id: VirtualRegisterId, value: T) {
        if let Some(slot) = self.0.get_mut(id.0 as usize) {
            *slot = Some(value);
        }
    }
    fn get(&self, id: &VirtualRegisterId) -> Option<&T> {
        self.0.get(id.0 as usize).and_then(Option::as_ref)
    }
    fn contains_key(&self, id: &VirtualRegisterId) -> bool {
        self.get(id).is_some()
    }
}

const SMALL_MAP_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

struct SplitMixHasher(u64);

impl std::hash::Hasher for SplitMixHasher {
    fn finish(&self) -> u64 {
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(byte);
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(value);
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ value;
    }
}

#[inline]
fn hash_small_map_key<K: std::hash::Hash>(key: &K) -> u64 {
    let mut hasher = SplitMixHasher(0x243f_6a88_85a3_08d3);
    key.hash(&mut hasher);
    std::hash::Hasher::finish(&hasher)
}

/// Inline-16-to-open-addressed associative table for non-dense keys.
struct SmallMap<K, V> {
    entries: Vec<(u64, K, V)>,
    slots: Option<Box<[u32]>>,
}

impl<K: Eq + std::hash::Hash, V> SmallMap<K, V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }

    fn find_index_with_hash(&self, key_hash: u64, key: &K) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(entry_hash, existing_key, _)| {
                    *entry_hash == key_hash && existing_key == key
                });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            let (entry_hash, existing_key, _) = &self.entries[entry_index];
            if *entry_hash == key_hash && existing_key == key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert(&mut self, key: K, value: V) {
        let key_hash = hash_small_map_key(&key);
        if let Some(entry_index) = self.find_index_with_hash(key_hash, &key) {
            self.entries[entry_index].2 = value;
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((key_hash, key, value));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > SMALL_MAP_INLINE_LIMIT {
            self.rehash();
        }
    }

    fn get(&self, key: &K) -> Option<&V> {
        let key_hash = hash_small_map_key(key);
        let entry_index = self.find_index_with_hash(key_hash, key)?;
        Some(&self.entries[entry_index].2)
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("small map exceeded u32 index limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "small map exceeded u32 index limit"
            );
            let mut slot_position = (*entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot = u32::try_from(entry_index).expect("small map exceeded u32 index limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "small map exceeded u32 index limit"
        );
        let key_hash = self.entries[entry_index].0;
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ElementDomain {
    Int { elem_size: u8 },
    Float32,
}

impl ElementDomain {
    fn elem_size(self) -> u8 {
        match self {
            Self::Int { elem_size } => elem_size,
            Self::Float32 => 4,
        }
    }

    fn vector_lanes(self) -> u64 {
        16 / u64::from(self.elem_size())
    }

    fn index_shift(self) -> u8 {
        match self.elem_size() {
            1 => 0,
            2 => 1,
            4 => 2,
            _ => unreachable!(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VectorBinaryOp {
    Difference {
        operation: absolute_difference::Operation,
        signed_term: bool,
    },
    AddU8x16,
    SubU8x16,
    BitAndU8x16,
    BitOrU8x16,
    BitXorU8x16,
    AddI16x8,
    SubI16x8,
    MulI16x8,
    AddU32x4,
    SubI32x4,
    MulI32x4,
    BitAndU32x4,
    BitOrU32x4,
    BitXorU32x4,
    AddF32x4,
    SubF32x4,
    MulF32x4,
}

impl VectorBinaryOp {
    fn integer(kind: SelectedInstructionKind, lane_bytes: u8) -> Option<Self> {
        use SelectedInstructionKind as Kind;
        match (kind, lane_bytes) {
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 1) => Some(Self::AddU8x16),
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 2) => Some(Self::AddI16x8),
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 4) => Some(Self::AddU32x4),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 1) => Some(Self::SubU8x16),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 2) => Some(Self::SubI16x8),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 4) => Some(Self::SubI32x4),
            (Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. }, 2) => Some(Self::MulI16x8),
            (Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. }, 4) => Some(Self::MulI32x4),
            (Kind::BitwiseAndI64, 1 | 2) => Some(Self::BitAndU8x16),
            (Kind::BitwiseAndI64, 4) => Some(Self::BitAndU32x4),
            (Kind::BitwiseOrI64, 1 | 2) => Some(Self::BitOrU8x16),
            (Kind::BitwiseOrI64, 4) => Some(Self::BitOrU32x4),
            (Kind::BitwiseXorI64, 1 | 2) => Some(Self::BitXorU8x16),
            (Kind::BitwiseXorI64, 4) => Some(Self::BitXorU32x4),
            _ => None,
        }
    }

    fn kind_and_key(
        self,
        constraints: &SelectedSelectionConstraints,
    ) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
        let keys = &constraints.keys;
        match self {
            Self::Difference { operation, .. } => operation.binary(constraints),
            Self::AddU8x16 => Some((
                SelectedInstructionKind::PackedAddU8x16Reg,
                keys.packed_add_u8x16_reg?,
            )),
            Self::SubU8x16 => Some((
                SelectedInstructionKind::PackedSubU8x16Reg,
                keys.packed_sub_u8x16_reg?,
            )),
            Self::BitAndU8x16 => Some((
                SelectedInstructionKind::PackedBitAndU8x16Reg,
                keys.packed_bit_and_u8x16_reg?,
            )),
            Self::BitOrU8x16 => Some((
                SelectedInstructionKind::PackedBitOrU8x16Reg,
                keys.packed_bit_or_u8x16_reg?,
            )),
            Self::BitXorU8x16 => Some((
                SelectedInstructionKind::PackedBitXorU64x2Reg,
                keys.packed_bit_xor_u64x2_reg?,
            )),
            Self::AddI16x8 => Some((
                SelectedInstructionKind::PackedAddI16x8Reg,
                keys.packed_add_i16x8_reg?,
            )),
            Self::SubI16x8 => Some((
                SelectedInstructionKind::PackedSubI16x8Reg,
                keys.packed_sub_i16x8_reg?,
            )),
            Self::MulI16x8 => Some((
                SelectedInstructionKind::PackedMulI16x8Reg,
                keys.packed_mul_i16x8_reg?,
            )),
            Self::AddU32x4 => Some((
                SelectedInstructionKind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg?,
            )),
            Self::SubI32x4 => Some((
                SelectedInstructionKind::PackedSubI32x4Reg,
                keys.packed_sub_i32x4_reg?,
            )),
            Self::MulI32x4 => Some((
                SelectedInstructionKind::PackedMulI32x4Reg,
                keys.packed_mul_i32x4_reg?,
            )),
            Self::BitAndU32x4 => Some((
                SelectedInstructionKind::PackedBitAndU32x4Reg,
                keys.packed_bit_and_u32x4_reg?,
            )),
            Self::BitOrU32x4 => Some((
                SelectedInstructionKind::PackedBitOrU32x4Reg,
                keys.packed_bit_or_u32x4_reg?,
            )),
            Self::BitXorU32x4 => Some((
                SelectedInstructionKind::PackedBitXorU32x4Reg,
                keys.packed_bit_xor_u32x4_reg?,
            )),
            Self::AddF32x4 => Some((
                SelectedInstructionKind::PackedAddF32x4Reg,
                keys.packed_add_f32x4_reg?,
            )),
            Self::SubF32x4 => Some((
                SelectedInstructionKind::PackedSubF32x4Reg,
                keys.packed_sub_f32x4_reg?,
            )),
            Self::MulF32x4 => Some((
                SelectedInstructionKind::PackedMulF32x4Reg,
                keys.packed_mul_f32x4_reg?,
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum BasePointerSource {
    /// Load base pointer from a loop-invariant slice view descriptor (`[desc + 0]`).
    Descriptor { desc_vreg: VirtualRegisterId },
    /// Base pointer is already in a loop-invariant GPR.
    Direct { ptr_vreg: VirtualRegisterId },
    /// Fold the scalar store displacement into its invariant base once.
    Field {
        root: VirtualRegisterId,
        byte_offset: u32,
    },
}

impl BasePointerSource {
    // Address folding may leave a field displacement on an indexed instruction
    // instead of forming the projected pointer first. Preserve it exactly. The
    // disjoint-field proof must still match the recorded offset and root.
    fn indexed_field(self, displacement: i32) -> Option<Self> {
        if displacement == 0 {
            return Some(self);
        }
        let Self::Direct { ptr_vreg } = self else {
            return None;
        };
        Some(Self::Field {
            root: ptr_vreg,
            byte_offset: displacement.try_into().ok()?,
        })
    }

    // Leave space in disp32 for the last transfer of a four-YMM group.
    fn sib_displacement(self) -> i32 {
        match self {
            Self::Field { byte_offset, .. } if byte_offset <= i32::MAX as u32 - 3 * 32 => {
                byte_offset as i32
            }
            _ => 0,
        }
    }

    fn root_vreg(self) -> VirtualRegisterId {
        match self {
            Self::Descriptor { desc_vreg } => desc_vreg,
            Self::Direct { ptr_vreg } => ptr_vreg,
            Self::Field { root, .. } => root,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum UniformScalar {
    Gpr(VirtualRegisterId),
    Float32(VirtualRegisterId),
    Literal(u64),
}

#[derive(Clone, Copy)]
struct BroadcastClasses {
    gpr: RegisterClassId,
    float32: Option<RegisterClassId>,
}

#[derive(Debug, Clone)]
enum VecDagNode {
    Broadcast(UniformScalar),
    Widening(widening::Operation),
    Load {
        lane_bytes: u8,
        base: BasePointerSource,
        place: PlaceId,
        instruction: SelectedInstructionId,
    },
    SignExtend {
        input: usize,
        shift: u8,
    },
    Binary {
        op: VectorBinaryOp,
        lhs: usize,
        rhs: usize,
    },
}

/// A register comparison may still be a literal loop bound when selection
/// had to materialize a constant too large for the compare instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoopLimit {
    Register(VirtualRegisterId),
    Constant(u64),
}

impl LoopLimit {
    fn unsigned(value: IntegerValue) -> Option<Self> {
        let IntegerValue::Unsigned(value) = value else {
            return None;
        };
        Some(Self::Constant(u64::try_from(value).ok()?))
    }
}

/// The scalar shift count may have been masked before the loop or in its
/// body. Preserve the word mask even though the final lanes are halfwords.
#[derive(Debug, Clone, Copy)]
enum WordShift {
    Masked(VirtualRegisterId),
    LowFiveBits(VirtualRegisterId),
}

#[derive(Debug, Clone, Copy)]
struct NarrowStore {
    source: BasePointerSource,
    source_displacement: u32,
    source_offset: Option<VirtualRegisterId>,
    conversion: NarrowConversion,
}

#[derive(Debug, Clone, Copy)]
enum NarrowConversion {
    Wrapping(Option<WordShift>),
    Saturating(saturating::Range, Option<saturating::Scale>),
}

impl NarrowStore {
    fn is_byte(self) -> bool {
        matches!(
            self.conversion,
            NarrowConversion::Saturating(saturating::Range::UnsignedByte, _)
        )
    }
}

#[derive(Clone, Copy)]
enum LoopOutput {
    Store {
        base: BasePointerSource,
        place: PlaceId,
        instruction: SelectedInstructionId,
    },
    Reduce(reduction::Reduction),
}

struct VectorizableLoop {
    header_block: SelectedBlockId,
    latch: SelectedBlockId,
    header_src_block: semantic_vocabulary::BlockId,
    owner_op: OperationId,
    iv: VirtualRegisterId,
    limit: LoopLimit,
    domain: ElementDomain,
    output: LoopOutput,
    dag: Vec<VecDagNode>,
    root: usize,
    narrow: Option<NarrowStore>,
    widening: bool,
}

impl VectorizableLoop {
    // A store or accumulator consumes its inputs after the full DAG.
    // The same lifetimes price unrolling and protect destructive SSE operands.
    fn last_uses(&self) -> Vec<usize> {
        let mut last_use = vec![0; self.dag.len()];
        for (position, node) in self.dag.iter().enumerate() {
            match *node {
                VecDagNode::Binary { lhs, rhs, .. } => {
                    last_use[lhs] = position;
                    last_use[rhs] = position;
                }
                VecDagNode::Widening(mut operation) => {
                    for &input in operation.operands().iter() {
                        last_use[input] = position;
                    }
                }
                VecDagNode::SignExtend { input, .. } => last_use[input] = position,
                VecDagNode::Broadcast(_) | VecDagNode::Load { .. } => {}
            }
        }
        last_use[self.root] = self.dag.len();
        if let LoopOutput::Reduce(sum) = self.output
            && let Some(multiplier) = sum.multiplier
        {
            last_use[multiplier] = self.dag.len();
        }
        last_use
    }
}

/// Features here come from the deployment, never from the compiler host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopIsa {
    Unavailable,
    Neon,
    X86(target::X86FeatureSet),
}

impl LoopIsa {
    pub fn for_target(
        profile: Option<target::TargetProfile>,
        features: target::X86FeatureSet,
    ) -> Self {
        use target::{TargetBaselineFeatures, TargetProfile};
        match profile {
            Some(TargetProfile::LinuxX64 | TargetProfile::MacosX64 | TargetProfile::WindowsX64) => {
                Self::X86(
                    features
                        .union(target::X86FeatureSet::BASELINE_X86_64)
                        .with_implied(),
                )
            }
            Some(profile)
                if matches!(target::target_profile_baseline_features(profile),
                Some(TargetBaselineFeatures::Aarch64(features)) if features.contains(target::Aarch64TargetFeature::Neon)) =>
            {
                Self::Neon
            }
            _ => Self::Unavailable,
        }
    }
}

/// Selection handles ordinary maps. Inlining and packed promotion can expose
/// signed conversions that were still calls at selection time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LoopPass {
    Selection {
        allow_vector128_copy: bool,
        isa: LoopIsa,
    },
    PromotedConversions {
        isa: LoopIsa,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum VectorizationError {
    MissingConstraint(RegisterConstraintKey),
    MalformedLoop,
}

fn row(
    catalog: &PreparedRegisterConstraintCatalog,
    key: RegisterConstraintKey,
) -> Result<&register_model::RegisterInstructionConstraint, VectorizationError> {
    catalog
        .constraint(key)
        .ok_or(VectorizationError::MissingConstraint(key))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockPredecessor {
    None,
    Single(SelectedBlockId),
    Multiple,
}

struct LoopCfgIndex {
    predecessors: Vec<BlockPredecessor>,
    block_index_by_id: Vec<usize>,
}

impl LoopCfgIndex {
    fn build(function: &SelectedFunction) -> Self {
        let table_len = function
            .blocks
            .iter()
            .map(|block| block.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut predecessors = vec![BlockPredecessor::None; table_len];
        let mut block_index_by_id = vec![usize::MAX; table_len];
        for (block_idx, block) in function.blocks.iter().enumerate() {
            block_index_by_id[block.id.0 as usize] = block_idx;
            for successor in terminator_successors(&block.terminator) {
                if let Some(slot) = predecessors.get_mut(successor.block.0 as usize) {
                    *slot = match *slot {
                        BlockPredecessor::None => BlockPredecessor::Single(block.id),
                        BlockPredecessor::Single(existing) if existing == block.id => {
                            BlockPredecessor::Single(existing)
                        }
                        BlockPredecessor::Single(_) | BlockPredecessor::Multiple => {
                            BlockPredecessor::Multiple
                        }
                    };
                }
            }
        }
        Self {
            predecessors,
            block_index_by_id,
        }
    }

    fn block<'a>(
        &self,
        function: &'a SelectedFunction,
        id: SelectedBlockId,
    ) -> Option<&'a SelectedBlock> {
        let idx = self
            .block_index_by_id
            .get(id.0 as usize)
            .copied()
            .unwrap_or(usize::MAX);
        function.blocks.get(idx)
    }
}

/// Inlined memory rows can still refer to a callee's places. Only the
/// caller's structural parameters can prove disjointness here. Track each
/// scalar copy or field projection with a single definition, regardless
/// of how many helper calls separate the access from the parameter.
#[derive(Clone, Copy)]
enum PointerOrigin {
    Undefined,
    Parameter(PlaceId),
    Projection(VirtualRegisterId, u32),
    Unknown,
}

impl PointerOrigin {
    fn index(function: &SelectedFunction) -> Vec<Self> {
        use selected_instructions::{SelectedCasePayloadTransport, SelectedValueTransport};
        let mut origins: Vec<_> = function
            .virtual_registers
            .iter()
            .map(|register| match register.origin {
                VirtualRegisterOrigin::StructuralParameter { place, .. }
                    if register.definition_site.is_none() =>
                {
                    Self::Parameter(place)
                }
                _ => Self::Undefined,
            })
            .collect();
        for block in &function.blocks {
            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for defined in instruction.vreg_defs() {
                    let slot = &mut origins[defined.0 as usize];
                    *slot = match (*slot, instruction.kind, instruction.operands.as_slice()) {
                        (Self::Undefined, SelectedInstructionKind::CopyI64, [input, result])
                            if result.virtual_register == defined =>
                        {
                            Self::Projection(input.virtual_register, 0)
                        }
                        (
                            Self::Undefined,
                            SelectedInstructionKind::AddressOffset { byte_offset },
                            [input, result],
                        ) if result.virtual_register == defined => {
                            Self::Projection(input.virtual_register, byte_offset)
                        }
                        _ => Self::Unknown,
                    };
                }
            }
            for edge in terminator_successors(&block.terminator) {
                for binding in &edge.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        origins[parameter.0 as usize] = Self::Unknown;
                    }
                }
                if let Some(case) = &edge.structural_case {
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                origins[parameter.0 as usize] = Self::Unknown;
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        origins
    }
}

struct MemoryPlaceIndex {
    pointer_origins: std::cell::OnceCell<Vec<PointerOrigin>>,
    // Memory rows are appended during emission, so their dense indices
    // remain stable while the function's access table grows.
    access_by_inst: Vec<u32>,
    copy_or_load0_def_by_vreg: Vec<Option<(SelectedInstructionId, VirtualRegisterId)>>,
}

impl MemoryPlaceIndex {
    fn build(function: &SelectedFunction) -> Self {
        let max_inst_id = function
            .memory_accesses
            .iter()
            .map(|a| a.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut access_by_inst = vec![u32::MAX; max_inst_id];
        for (index, access) in function.memory_accesses.iter().enumerate() {
            let slot = &mut access_by_inst[access.instruction.0 as usize];
            if *slot == u32::MAX {
                *slot = u32::try_from(index).unwrap_or(u32::MAX);
            }
        }
        let vreg_len = function.virtual_registers.len();
        let mut copy_or_load0_def_by_vreg = vec![None; vreg_len];
        for block in &function.blocks {
            for inst in &block.instructions {
                if inst.operands.len() == 2
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::Load64 { byte_offset: 0 }
                    )
                {
                    let dst_idx = inst.operands[1].virtual_register.0 as usize;
                    if dst_idx < vreg_len && copy_or_load0_def_by_vreg[dst_idx].is_none() {
                        copy_or_load0_def_by_vreg[dst_idx] =
                            Some((inst.id, inst.operands[0].virtual_register));
                    }
                }
            }
        }
        Self {
            pointer_origins: std::cell::OnceCell::new(),
            access_by_inst,
            copy_or_load0_def_by_vreg,
        }
    }

    fn projected_parameter(
        &self,
        function: &SelectedFunction,
        mut register: VirtualRegisterId,
    ) -> Option<(PlaceId, u32)> {
        let origins = self
            .pointer_origins
            .get_or_init(|| PointerOrigin::index(function));
        let mut byte_offset = 0u32;
        // A chain longer than the register table contains a cycle.
        for _ in 0..origins.len() {
            match *origins.get(register.0 as usize)? {
                PointerOrigin::Parameter(place) => return Some((place, byte_offset)),
                PointerOrigin::Projection(input, displacement) => {
                    byte_offset = byte_offset.checked_add(displacement)?;
                    register = input;
                }
                PointerOrigin::Undefined | PointerOrigin::Unknown => return None,
            }
        }
        None
    }

    fn mixed_width_parameter(
        &self,
        function: &SelectedFunction,
        entry: &SelectedBlock,
        structural: &target_vocabulary::LegalizedStructuralContract,
        base: BasePointerSource,
    ) -> Option<PlaceId> {
        let root = base.root_vreg();
        if let Some((place, 0)) = self.projected_parameter(function, root) {
            return Some(place);
        }
        // Descriptor cleanup can hoist the data pointer into the one
        // preheader. Keep using that pointer. Only a view's first word
        // identifies its data, never an arbitrary record's first field.
        let BasePointerSource::Direct { .. } = base else {
            return None;
        };
        let load = entry
            .instructions
            .iter()
            .rev()
            .find(|inst| inst.vreg_defs().any(|def| def == root))?;
        let (SelectedInstructionKind::Load64 { byte_offset: 0 }, [descriptor, _]) =
            (load.kind, load.operands.as_slice())
        else {
            return None;
        };
        self.view_data_parameter(function, structural, descriptor.virtual_register)
    }

    fn view_data_parameter(
        &self,
        function: &SelectedFunction,
        structural: &target_vocabulary::LegalizedStructuralContract,
        descriptor: VirtualRegisterId,
    ) -> Option<PlaceId> {
        let (place, 0) = self.projected_parameter(function, descriptor)? else {
            return None;
        };
        let parameter = structural
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == place)?;
        let declaration = structural.structural_type(parameter.semantic.structural_type)?;
        matches!(
            declaration.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                )
        )
        .then_some(place)
    }

    fn access<'a>(
        &self,
        function: &'a SelectedFunction,
        instruction: SelectedInstructionId,
    ) -> Option<&'a SelectedMemoryAccess> {
        let index = *self.access_by_inst.get(instruction.0 as usize)?;
        if index == u32::MAX {
            return None;
        }
        function.memory_accesses.get(index as usize)
    }
}

#[derive(Clone, Copy)]
struct VectorMemory {
    profile: &'static crate::simd_cost::SimdProfile,
    load: RegisterConstraintKey,
    store: RegisterConstraintKey,
    indexed: bool,
    x86: bool,
    wide: bool,
}

impl VectorMemory {
    fn sign_extension(
        self,
        count: u8,
        constraints: &SelectedSelectionConstraints,
    ) -> [(SelectedInstructionKind, Option<RegisterConstraintKey>); 2] {
        let keys = &constraints.keys;
        if self.wide {
            [
                (
                    SelectedInstructionKind::PackedSllI32x8Reg { count },
                    keys.packed_copy_256_reg,
                ),
                (
                    SelectedInstructionKind::PackedSraI32x8Reg { count },
                    keys.packed_copy_256_reg,
                ),
            ]
        } else {
            [
                (
                    SelectedInstructionKind::PackedShiftLeftU32x4Reg { count },
                    keys.packed_shift_left_u32x4_reg,
                ),
                (
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count },
                    keys.packed_shift_right_i32x4_reg,
                ),
            ]
        }
    }
}

#[cfg(test)]
fn vectorize_scalar_loops_with_policy(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    allowed: bool,
    allow_copies: bool,
    has_neon: bool,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), VectorizationError> {
    if !allowed {
        return Ok(());
    }
    vectorize_scalar_loops(
        function,
        structural,
        LoopPass::Selection {
            allow_vector128_copy: allow_copies,
            isa: if has_neon {
                LoopIsa::Neon
            } else if catalog.architecture() == target::Architecture::X86_64 {
                LoopIsa::X86(
                    target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx)
                        .with_implied(),
                )
            } else {
                LoopIsa::Unavailable
            },
        },
        match catalog.architecture() {
            target::Architecture::X86_64 => target::NativeTarget::linux_x64(),
            _ => target::NativeTarget::macos_arm64(),
        },
        constraints,
        catalog,
    )
}

pub fn vectorize_scalar_loops(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    pass: LoopPass,
    target: target::NativeTarget,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), VectorizationError> {
    let (allow_vector128_copy, isa) = match pass {
        LoopPass::Selection {
            allow_vector128_copy,
            isa,
        } => (allow_vector128_copy, isa),
        LoopPass::PromotedConversions { isa } => (true, isa),
    };
    if isa == LoopIsa::Unavailable || function.blocks.len() < 2 {
        return Ok(());
    }
    let x86 = matches!(isa, LoopIsa::X86(_));
    // Only NEON implements read-only reductions. All maps need an
    // exclusive output, including those exposed after promotion.
    let may_reduce = || {
        isa == LoopIsa::Neon
            && function
                .instructions()
                .any(|inst| inst.kind == SelectedInstructionKind::WrappingAddI64)
    };
    if !has_exclusive_structural_parameter(structural) && !may_reduce() {
        return Ok(());
    }
    let Some(load128_key) = constraints.keys.packed_load_128 else {
        return Ok(());
    };
    let Some(store128_key) = constraints.keys.packed_store_128 else {
        return Ok(());
    };
    let load128_row = row(catalog, load128_key)?;
    let store128_row = row(catalog, store128_key)?;
    if load128_row.operands.len() != 2 || store128_row.operands.len() != 2 {
        return Ok(());
    }
    let gpr_class = load128_row.operands[0].class;
    let vec128_class = load128_row.operands[1].class;

    let broadcast_classes = constraints.keys.packed_broadcast_gpr.is_some().then(|| {
        let float32 = constraints
            .keys
            .float32_to_bits
            .and_then(|key| catalog.constraint(key))
            .and_then(|row| match row.operands.as_slice() {
                [input, output] if output.class == gpr_class => Some(input.class),
                _ => None,
            });
        BroadcastClasses {
            gpr: gpr_class,
            float32,
        }
    });
    // The indexed 128-bit forms share the packed indexed memory rows.
    let profile = crate::simd_cost::SimdProfile::for_target(target);
    let memory = match (
        constraints.keys.packed_load32_indexed,
        constraints.keys.packed_store32_indexed,
    ) {
        (Some(load), Some(store)) => VectorMemory {
            profile,
            load,
            store,
            indexed: true,
            x86,
            wide: false,
        },
        _ if x86 => return Ok(()),
        _ => VectorMemory {
            profile,
            load: load128_key,
            store: store128_key,
            indexed: false,
            x86,
            wide: false,
        },
    };
    if matches!(pass, LoopPass::PromotedConversions { .. })
        && (!memory.indexed
            || !function.instructions().any(|instruction| {
                signed_lane_width(instruction.kind).is_some()
                    || is_narrow_store(instruction.kind)
                    || matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. })
                    || matches!(unit_stride_load_bytes(instruction.kind, true), Some(1 | 2))
            }))
    {
        return Ok(());
    }
    let initial_block_count = function.blocks.len();
    let mut cfg_index: Option<LoopCfgIndex> = None;
    let mut place_index: Option<MemoryPlaceIndex> = None;
    let mut candidates = Vec::new();
    for block_idx in 0..initial_block_count {
        if let Ok(candidate) = analyze_loop_at_header(
            function,
            structural,
            block_idx,
            constraints,
            &mut cfg_index,
            &mut place_index,
            broadcast_classes,
            pass,
        ) && (allow_vector128_copy
            || matches!(candidate.output, LoopOutput::Reduce(_))
            || !matches!(candidate.dag.as_slice(), [VecDagNode::Load { .. }]))
        {
            candidates.push(candidate);
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let place_index = place_index
        .as_ref()
        .ok_or(VectorizationError::MalformedLoop)?;
    for candidate in candidates {
        let (memory, vector_class) = match isa {
            LoopIsa::X86(features) => {
                let Some(plan) = x86::plan(
                    &candidate,
                    features,
                    memory,
                    vec128_class,
                    constraints,
                    catalog,
                ) else {
                    continue;
                };
                plan
            }
            _ => (memory, vec128_class),
        };
        transform_loop(
            function,
            &candidate,
            place_index,
            constraints,
            catalog,
            memory,
            gpr_class,
            vector_class,
            &mut next_inst_id,
        )?;
    }

    Ok(())
}

/// Normalize the branch to an unsigned index < exclusive limit test. A
/// greater-than branch reverses the two registers, never an immediate.
fn match_header_branch(
    block: &SelectedBlock,
    reloads: usize,
) -> Option<(VirtualRegisterId, LoopLimit, &SelectedSuccessor)> {
    let (compare, setup) = block.instructions.get(reloads..)?.split_last()?;
    let (body, reversed) = match &block.terminator {
        SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. } => {
            (when_less, false)
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan { when_greater, .. } => {
            (when_greater, true)
        }
        _ => return None,
    };
    let (index, limit) = match (compare.kind, compare.operands.as_slice()) {
        (SelectedInstructionKind::CompareI64, [left, right]) => {
            let (index, bound) = if reversed {
                (right, left)
            } else {
                (left, right)
            };
            let register = bound.virtual_register;
            let limit = match setup {
                [] => LoopLimit::Register(register),
                [constant] if constant.vreg_defs().eq([register]) => {
                    let SelectedInstructionKind::MaterializeI64 { value } = constant.kind else {
                        return None;
                    };
                    LoopLimit::unsigned(value)?
                }
                _ => return None,
            };
            (index.virtual_register, limit)
        }
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index])
            if !reversed && setup.is_empty() =>
        {
            (index.virtual_register, LoopLimit::unsigned(immediate)?)
        }
        _ => return None,
    };
    Some((index, limit, body))
}

fn parameter_is_exclusive(
    structural: &target_vocabulary::LegalizedStructuralContract,
    parameter: &target_vocabulary::LegalizedCallUnitParameter,
) -> bool {
    if matches!(
        parameter.semantic.access,
        StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned
    ) {
        return true;
    }
    structural
        .structural_type(parameter.semantic.structural_type)
        .is_some_and(|decl| {
            matches!(
                decl.shape,
                terminal_psi::StructuralTypeShape::ElementView {
                    access: Some(
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ),
                    ..
                } | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                    } | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                        ..
                    }
                )
            )
        })
}

fn has_exclusive_structural_parameter(
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
) -> bool {
    structural.is_some_and(|contract| {
        contract
            .parameters
            .iter()
            .any(|parameter| parameter_is_exclusive(contract, parameter))
    })
}

/// Verify Stage-03 non-aliasing / disjointness between `dst_place` and all `src_places`.
pub fn proves_stage03_disjointness(
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    dst_place: PlaceId,
    src_places: &[PlaceId],
) -> bool {
    if src_places.is_empty() {
        return false;
    }
    // 1. Written place must be strictly distinct from every read place.
    if src_places.contains(&dst_place) {
        return false;
    }
    let Some(structural) = structural else {
        return false;
    };

    // 2. Written place must be a Stage-03 exclusively borrowed or owned parameter
    //    (either direct MutableBorrow/WriteOnlyBorrow/Owned access, or a mutable
    //    view descriptor whose structural type carries MutableBorrow/WriteOnlyBorrow).
    let dst_param = structural
        .parameters
        .iter()
        .find(|p| p.semantic.place == dst_place);
    let dst_is_exclusive_param = dst_param.is_some_and(|p| parameter_is_exclusive(structural, p));
    if !dst_is_exclusive_param {
        return false;
    }

    // 3. Every read place must be a distinct structural parameter (guaranteed
    //    non-aliasing with an ExclusiveBorrow/Owned parameter by Stage 03) or
    //    a distinct declared local place.
    for &src_place in src_places {
        let is_param = structural
            .parameters
            .iter()
            .any(|p| p.semantic.place == src_place);
        let is_local = structural
            .structural_places
            .iter()
            .any(|p| p.id == src_place);
        if !is_param && !is_local {
            return false;
        }
    }
    true
}

/// Resolve the `PlaceId` associated with a memory instruction or its descriptor vreg
/// (following `CopyI64` / `Load64 { byte_offset: 0 }` forwarding chains in O(1) per hop).
fn resolve_memory_place(
    function: &SelectedFunction,
    place_index: &MemoryPlaceIndex,
    inst_id: SelectedInstructionId,
    base: BasePointerSource,
) -> Option<PlaceId> {
    if let Some(access) = place_index.access(function, inst_id) {
        return Some(access.place);
    }
    let mut cur = base.root_vreg();
    for _ in 0..8 {
        if let Some(vreg) = function.virtual_register(cur) {
            match vreg.origin {
                VirtualRegisterOrigin::StructuralParameter { place, .. }
                | VirtualRegisterOrigin::StructuralObservation { place, .. }
                | VirtualRegisterOrigin::AbiTransport { place, .. } => return Some(place),
                _ => {}
            }
        }
        let Some((def_inst_id, next)) = place_index
            .copy_or_load0_def_by_vreg
            .get(cur.0 as usize)
            .copied()
            .flatten()
        else {
            break;
        };
        if let Some(access) = place_index.access(function, def_inst_id) {
            return Some(access.place);
        }
        if next != cur {
            cur = next;
        } else {
            break;
        }
    }
    None
}

/// The selected memory opcode determines the bytes fetched. The arithmetic
/// width can differ after the load, including when selection folded a cast.
fn unit_stride_load_bytes(kind: SelectedInstructionKind, promoted: bool) -> Option<u8> {
    use SelectedInstructionKind as Kind;
    match kind {
        Kind::Load8Indexed | Kind::Load8 { byte_offset: 0 } => Some(1),
        Kind::Load16Indexed | Kind::Load16 { byte_offset: 0 } => Some(2),
        Kind::Load32Indexed | Kind::Load32 { byte_offset: 0 } => Some(4),
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } if (byte_offset == 0 || promoted && byte_offset > 0)
            && byte_size == scale
            && matches!(byte_size, 1 | 2 | 4) =>
        {
            Some(byte_size)
        }
        _ => None,
    }
}

fn is_narrow_store(kind: SelectedInstructionKind) -> bool {
    matches!(kind, SelectedInstructionKind::StoreIndexed {
            byte_offset: 0, byte_size, scale
        } if matches!(byte_size, 1 | 2) && byte_size == scale)
}

fn signed_lane_width(kind: SelectedInstructionKind) -> Option<u8> {
    match kind {
        SelectedInstructionKind::SignExtendI8 => Some(8),
        SelectedInstructionKind::SignExtendI16 => Some(16),
        SelectedInstructionKind::ExtendIntegerWord(extension)
            if extension.is_signed() && (1..32).contains(&extension.bits()) =>
        {
            Some(extension.bits())
        }
        _ => None,
    }
}

/// For an indexed array field the scalar instruction can already use a
/// projected pointer, or carry the displacement on the final store. Only
/// accept a projection defined on the sole incoming path, with the root
/// unchanged between that definition and the loop.
fn field_root(
    base: BasePointerSource,
    byte_offset: u32,
    entry: &SelectedBlock,
) -> Option<VirtualRegisterId> {
    match base {
        BasePointerSource::Direct { ptr_vreg } if byte_offset == 0 => Some(ptr_vreg),
        BasePointerSource::Field {
            root,
            byte_offset: displacement,
        } if displacement == byte_offset => Some(root),
        BasePointerSource::Direct { ptr_vreg } => {
            let definition = entry
                .instructions
                .iter()
                .rposition(|inst| inst.vreg_defs().any(|id| id == ptr_vreg))?;
            let address = &entry.instructions[definition];
            if address.kind != (SelectedInstructionKind::AddressOffset { byte_offset }) {
                return None;
            }
            let [source, result] = address.operands.as_slice() else {
                return None;
            };
            let root = source.virtual_register;
            if result.virtual_register != ptr_vreg
                || root == ptr_vreg
                || entry.instructions[definition + 1..]
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&entry.terminator)))
                    .any(|inst| inst.vreg_defs().any(|id| id == root || id == ptr_vreg))
            {
                return None;
            }
            Some(root)
        }
        _ => None,
    }
}

/// Distinct fields can share the same exclusive parameter. Require both
/// indexed access contracts to cover the entire fixed trip range, even
/// when the incoming index happens to skip a prefix.
fn disjoint_array_fields(
    entry: &SelectedBlock,
    limit: LoopLimit,
    width: u8,
    read: (&SelectedMemoryAccess, BasePointerSource),
    write: (&SelectedMemoryAccess, BasePointerSource),
) -> bool {
    let LoopLimit::Constant(end) = limit else {
        return false;
    };
    let (load, source) = read;
    let (store, destination) = write;
    let SelectedMemoryAccessRole::ReadIndexedPrimitive {
        index,
        stride,
        extent: Some(source_len),
        ..
    } = load.role
    else {
        return false;
    };
    let SelectedMemoryAccessRole::WriteIndexedPrimitive {
        index: target_index,
        stride: target_stride,
        extent: Some(destination_len),
        ..
    } = store.role
    else {
        return false;
    };
    let Some(root) = field_root(source, load.byte_offset, entry) else {
        return false;
    };
    if load.place != store.place
        || field_root(destination, store.byte_offset, entry) != Some(root)
        || index != target_index
        || stride != u32::from(width)
        || target_stride != stride
        || load.byte_count != stride
        || store.byte_count != stride
        || end > source_len.min(destination_len)
    {
        return false;
    }
    let Some(bytes) = end.checked_mul(u64::from(width)) else {
        return false;
    };
    let low = u64::from(load.byte_offset.min(store.byte_offset));
    let high = u64::from(load.byte_offset.max(store.byte_offset));
    high.checked_add(bytes).is_some() && high - low >= bytes
}

fn analyze_loop_at_header(
    function: &SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    header_idx: usize,
    constraints: &SelectedSelectionConstraints,
    cfg_index_opt: &mut Option<LoopCfgIndex>,
    place_index_opt: &mut Option<MemoryPlaceIndex>,
    broadcast_classes: Option<BroadcastClasses>,
    pass: LoopPass,
) -> Result<VectorizableLoop, &'static str> {
    let header = &function.blocks[header_idx];
    let header_src_block = match header.origin {
        SelectedBlockOrigin::Source(source) => source,
        SelectedBlockOrigin::Operation { source, .. }
            if matches!(pass, LoopPass::PromotedConversions { .. }) =>
        {
            source
        }
        _ => return Err("header_not_source"),
    };
    let bases = reduction::ForwardedBases::parse(header).ok_or("invalid_base_reload")?;
    let reloads = bases.instruction_count();
    let (iv, limit, body_edge) = match_header_branch(header, reloads).ok_or("no_header_branch")?;
    if limit == LoopLimit::Register(iv) {
        return Err("iv_eq_limit");
    }

    // `iv` and `limit` must be live-in to `header` (not defined inside `header`).
    for inst in &header.instructions {
        if inst
            .vreg_defs()
            .any(|defined| defined == iv || limit == LoopLimit::Register(defined))
        {
            return Err("iv_or_limit_defined_in_header");
        }
    }

    let cfg_index = cfg_index_opt.get_or_insert_with(|| LoopCfgIndex::build(function));

    // Keep both arms of a proved invariant choice in the liveness checks.
    // Only the symbolic walk below treats the two identical reads as one.
    let promoted = matches!(pass, LoopPass::PromotedConversions { .. });
    let mut diamond = None;
    const MAX_CHAIN_BLOCKS: usize = 8;
    let mut loop_blocks = [SelectedBlockId(0); MAX_CHAIN_BLOCKS];
    let mut loop_block_count = 0usize;
    let mut cur_id = body_edge.block;
    let mut prev_id = header.id;
    loop {
        if cur_id == header.id {
            break;
        }
        if loop_block_count >= MAX_CHAIN_BLOCKS || loop_blocks[..loop_block_count].contains(&cur_id)
        {
            return Err("chain_too_long_or_cycle");
        }
        let at_join = diamond
            .as_ref()
            .is_some_and(|choice: &saturating::Diamond| choice.join == cur_id);
        if !at_join
            && cfg_index.predecessors.get(cur_id.0 as usize).copied()
                != Some(BlockPredecessor::Single(prev_id))
        {
            return Err("chain_multi_pred");
        }
        let blk = cfg_index.block(function, cur_id).ok_or("missing_block")?;
        let next_id = match &blk.terminator {
            SelectedTerminator::Jump { successor, .. } => successor.block,
            _ if promoted && loop_block_count == 0 => {
                let choice = saturating::Diamond::recognize(function, cfg_index, blk, iv)
                    .ok_or("unproved_choice")?;
                if [choice.raw, choice.adjusted, choice.join].contains(&header.id)
                    || choice.join == cur_id
                {
                    return Err("invalid_choice_cycle");
                }
                loop_blocks[..3].copy_from_slice(&[cur_id, choice.raw, choice.adjusted]);
                loop_block_count = 3;
                cur_id = choice.join;
                diamond = Some(choice);
                continue;
            }
            _ => return Err("chain_non_jump"),
        };
        loop_blocks[loop_block_count] = cur_id;
        loop_block_count += 1;
        prev_id = cur_id;
        cur_id = next_id;
    }
    if loop_block_count == 0 {
        return Err("empty_chain");
    }
    let loop_blocks = &loop_blocks[..loop_block_count];

    // Require a unit-stride load and identify the output (store or carried
    // sum) before allocating register tables. Track only observed auxiliaries.
    let mut has_select = false;
    let mut smallest_load = u8::MAX;
    let mut largest_load = 0;
    let mut destination_bytes = 0;
    let mut has_conversion = false;
    let mut has_narrow_store = false;
    let mut has_local_slot_op = false;
    let mut has_uniform_definition = false;
    let mut has_desc_load = false;
    let mut has_scaled_iv = false;
    for &bid in loop_blocks {
        let block = cfg_index.block(function, bid).ok_or("missing_body_blk")?;
        for inst in &block.instructions {
            has_select |=
                promoted && matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. });
            has_conversion |= promoted && signed_lane_width(inst.kind).is_some();
            has_narrow_store |= promoted && is_narrow_store(inst.kind);
            match inst.kind {
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: byte_size @ (1 | 2 | 4),
                } if byte_offset == 0 || promoted => destination_bytes = byte_size,
                SelectedInstructionKind::StoreIndexed {
                    byte_offset,
                    byte_size,
                    scale,
                } if (byte_offset == 0 || promoted && byte_offset > 0)
                    && byte_size == scale
                    && matches!(byte_size, 1 | 2 | 4) =>
                {
                    destination_bytes = byte_size;
                }
                SelectedInstructionKind::MaterializeI64 { .. } => has_uniform_definition = true,
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::CopyFloat64
                | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
                    if broadcast_classes.is_some() =>
                {
                    has_uniform_definition = true
                }
                SelectedInstructionKind::Load64 { byte_offset: 0 } => has_desc_load = true,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 | 2 } => {
                    has_scaled_iv = true;
                }
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                }
                | SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_slot_op = true,
                kind => {
                    if let Some(bytes) = unit_stride_load_bytes(kind, promoted) {
                        smallest_load = smallest_load.min(bytes);
                        largest_load = largest_load.max(bytes);
                    }
                }
            }
        }
    }
    let can_narrow = has_narrow_store
        && (constraints
            .keys
            .packed_narrow_i32x4_to_i16x4_wrapping_reg
            .is_some()
            || constraints
                .keys
                .packed_narrow_i32x4_to_i16x4_saturating_reg
                .is_some());
    let neon = matches!(
        pass,
        LoopPass::Selection {
            isa: LoopIsa::Neon,
            ..
        } | LoopPass::PromotedConversions { isa: LoopIsa::Neon }
    );
    if has_select
        && neon
        && reloads == 0
        && largest_load != 0
        && let Some(candidate) = absolute_difference::recognize(
            function,
            structural,
            header,
            loop_blocks,
            place_index_opt.get_or_insert_with(|| MemoryPlaceIndex::build(function)),
            constraints,
        )
    {
        return Ok(candidate);
    }
    let widening = (smallest_load < destination_bytes && largest_load <= destination_bytes)
        .then_some(destination_bytes);
    if widening.is_some()
        && (!neon
            || broadcast_classes.is_none()
            || constraints.keys.packed_load32_indexed.is_none()
            || constraints.keys.packed_store32_indexed.is_none())
    {
        return Err("missing_neon_indexed_memory");
    }
    if promoted && !has_conversion && !can_narrow && widening.is_none() {
        return Err("no_new_conversion");
    }
    if largest_load == 0 {
        return Err("no_load");
    }
    let recurrence = if destination_bytes != 0 {
        if reloads != 0 {
            return Err("store_with_base_reload");
        }
        None
    } else {
        if !matches!(
            pass,
            LoopPass::Selection {
                isa: LoopIsa::Neon,
                ..
            }
        ) || matches!(limit, LoopLimit::Constant(end) if !(4..=(u64::MAX >> 2)).contains(&end))
            || constraints.keys.packed_load32_indexed.is_none()
            || constraints.keys.packed_store32_indexed.is_none()
        {
            return Err("no_store");
        }
        Some(
            reduction::Recurrence::recognize(function, loop_blocks, iv, limit)
                .ok_or("not_a_reduction")?,
        )
    };

    // Collect all virtual registers defined in loop blocks (excluding `iv` itself),
    // and verify:
    // - `limit` is never redefined inside the loop,
    // - NO register defined inside the loop (other than `iv`) is used outside the loop.
    let vreg_len = function.virtual_registers.len();
    let mut loop_defs = VregSet::new(vreg_len);
    // The scalar alias and constant tables describe a single definition.
    // Reject new broadcasts when a second write or edge transfer could make
    // those facts stale. The induction backedge is checked separately below.
    let rebinds =
        |edge: &SelectedSuccessor| {
            edge.structural_case.is_some()
            || (promoted && !edge.structural_bindings.is_empty())
            || (widening.is_some()
                && edge.structural_bindings.iter().any(|binding| {
                    !matches!(
                        binding.transport,
                        selected_instructions::SelectedStructuralTransport::Unused
                    )
                }))
            || (recurrence.is_some()
                && edge.structural_bindings.iter().any(|binding| !bases.preserves(binding)))
            || (edge.block != header.id && edge.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { parameter, argument }
                        if parameter != argument
                )
            }))
        };
    let mut stable_inputs = !rebinds(body_edge);
    for &bid in loop_blocks {
        let blk = cfg_index.block(function, bid).ok_or("missing_loop_block")?;
        for inst in &blk.instructions {
            for def in inst.vreg_defs() {
                if limit == LoopLimit::Register(def) {
                    return Err("limit_modified");
                }
                // A folded compare/select or rescale must not hide a write
                // to the scalar induction variable. Only the explicit unit
                // increment and its checked backedge copy may define it.
                if (promoted || recurrence.is_some())
                    && def == iv
                    && !matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                    )
                {
                    return Err("unexpected_index_write");
                }
                // The final copies on mutually exclusive arms define one joined value.
                if loop_defs.contains(&def)
                    && !diamond.as_ref().is_some_and(|choice| {
                        bid == choice.adjusted
                            && def == choice.result
                            && blk
                                .instructions
                                .last()
                                .is_some_and(|last| last.id == inst.id)
                    })
                {
                    stable_inputs = false;
                }
                loop_defs.insert(def);
            }
        }
        if stable_inputs
            && let SelectedTerminator::Jump { successor, .. } = &blk.terminator
            && rebinds(successor)
        {
            stable_inputs = false;
        }
        let term = terminator_instruction(&blk.terminator);
        if term.vreg_defs().next().is_some() {
            return Err("term_defs");
        }
    }

    if widening.is_some() && !stable_inputs {
        return Err("unstable_widening_input");
    }
    if recurrence.is_some() && !stable_inputs {
        return Err("unstable_reduction_input");
    }
    if header.instructions[..reloads]
        .iter()
        .flat_map(SelectedInstruction::vreg_defs)
        .any(|register| loop_defs.contains(&register))
    {
        return Err("overwritten_base_reload");
    }
    let broadcast_classes = broadcast_classes.filter(|_| stable_inputs);

    // Single pass over non-loop blocks: verify no loop-defined register escapes
    // and record local stack slots referenced outside the loop (when needed).
    let mut entry = None;
    let mut slots_used_outside_loop: Vec<LocalStorageSlotId> = Vec::new();
    for block in function.blocks.iter() {
        if loop_blocks.contains(&block.id) {
            continue;
        }
        // An exact number of groups skips the scalar body entirely. An
        // outgoing edge must not observe its last scalar temporary.
        if recurrence.is_some() || widening.is_some() {
            for edge in terminator_successors(&block.terminator) {
                let mut escapes = false;
                selected_instructions::compaction::successor_registers(edge, |_, register| {
                    escapes |= register != iv && loop_defs.contains(&register);
                });
                if escapes {
                    return Err("loop_def_live_out_edge");
                }
            }
        }
        if promoted {
            for edge in terminator_successors(&block.terminator) {
                if diamond
                    .as_ref()
                    .is_some_and(|choice| choice.join == edge.block)
                {
                    return Err("external_choice_predecessor");
                }
                if edge.block == header.id
                    && (entry.replace(block).is_some()
                        || !edge.bindings.is_empty()
                        || !edge.structural_bindings.is_empty()
                        || edge.structural_case.is_some())
                {
                    return Err("ambiguous_conversion_entry");
                }
            }
        }
        for inst in &block.instructions {
            for used in inst.vreg_uses() {
                if used != iv && loop_defs.contains(&used) {
                    return Err("loop_def_live_out");
                }
            }
        }
        if has_local_slot_op {
            // A terminator or structural edge can observe a descriptor
            // even when no outside instruction explicitly loads its slot.
            use selected_instructions::BlockSlotEvent;
            let summary = function
                .blocks
                .block_slot_summary(block.id.0 as usize)
                .ok_or("missing_slot_summary")?;
            slots_used_outside_loop.extend(summary.events.iter().map(|event| match *event {
                BlockSlotEvent::FrameAddress { slot, .. }
                | BlockSlotEvent::Store { slot, .. }
                | BlockSlotEvent::Load { slot, .. }
                | BlockSlotEvent::Invalidate { slot } => slot,
            }));
        }
        let term = terminator_instruction(&block.terminator);
        for used in term.vreg_uses() {
            if used != iv && loop_defs.contains(&used) {
                return Err("loop_def_live_out_term");
            }
        }
    }
    if slots_used_outside_loop.len() > 1 {
        if !slots_used_outside_loop.is_sorted() {
            slots_used_outside_loop.sort_unstable();
        }
        slots_used_outside_loop.dedup();
    }

    if promoted && (entry.is_none() || !stable_inputs || function.entry_block == header.id) {
        return Err("unstable_conversion_input");
    }
    let backedge_bindings = match &cfg_index
        .block(function, *loop_blocks.last().ok_or("empty_chain")?)
        .ok_or("missing_backedge_blk")?
        .terminator
    {
        SelectedTerminator::Jump { successor, .. } => &successor.bindings,
        _ => return Err("backedge_not_jump"),
    };

    let place_index = place_index_opt.get_or_insert_with(|| MemoryPlaceIndex::build(function));

    // Symbolic tracking across the linear loop body chain (only allocate
    // optional auxiliary tables when the pre-scan observed their defining ops):
    let mut iv_aliases = VregSet::new(vreg_len);
    iv_aliases.insert(iv);
    let mut uniform: VregTable<UniformScalar> =
        VregTable::new(if has_uniform_definition { vreg_len } else { 0 });
    let mut desc_loads: VregTable<(BasePointerSource, Option<PlaceId>)> =
        VregTable::new(if has_desc_load { vreg_len } else { 0 });
    let mut scaled_iv: VregTable<u8> = VregTable::new(if has_scaled_iv { vreg_len } else { 0 });
    let mut indexed_addr: VregTable<(BasePointerSource, Option<PlaceId>, u8)> =
        VregTable::new(vreg_len);
    let mut slot_ptr_vregs: VregTable<(LocalStorageSlotId, u32)> =
        VregTable::new(if has_local_slot_op { vreg_len } else { 0 });
    let mut local_slot_addr: SmallMap<
        LocalStorageSlotId,
        (BasePointerSource, Option<PlaceId>, u8),
    > = SmallMap::new();
    let mut dag: Vec<VecDagNode> = Vec::new();
    let mut dag_of: VregTable<usize> = VregTable::new(vreg_len);
    let mut broadcasts = SmallMap::<UniformScalar, usize>::new();
    let mut inferred_elem_size = widening;
    let mut saw_float_op = false;
    let mut saw_int_op = false;

    let mut store_info: Option<(BasePointerSource, PlaceId, usize, u8, SelectedInstructionId)> =
        None;
    let mut reduction_root = None;
    let mut iv_incremented_to: Option<VirtualRegisterId> = None;
    let mut iv_updated_in_place = false;
    let mut offset_index = None;
    let mut source_offset = None;
    let mut masked_count = None;
    let mut shifted_word = None;
    let mut narrow = None;
    let mut signed_word = None;
    let mut clamped = None;
    let mut scale_word = diamond.as_ref().map(|choice| choice.scale);

    let resolve_base = |vreg: VirtualRegisterId,
                        desc_loads: &VregTable<(BasePointerSource, Option<PlaceId>)>|
     -> Option<(BasePointerSource, Option<PlaceId>)> {
        if let Some(&entry) = desc_loads.get(&vreg) {
            Some(entry)
        } else if !loop_defs.contains(&vreg) && vreg != iv {
            Some((BasePointerSource::Direct { ptr_vreg: vreg }, None))
        } else {
            None
        }
    };

    let access_place = |base: BasePointerSource, known: Option<PlaceId>, instruction| {
        if widening.is_some() {
            // Only a view's first word is a proved data pointer, whether
            // the descriptor load is inside the loop or already hoisted.
            if let BasePointerSource::Descriptor { desc_vreg } = base {
                return place_index.view_data_parameter(function, structural?, desc_vreg);
            }
            if promoted {
                // A callee's memory row can name an unrelated caller parameter.
                return place_index.mixed_width_parameter(function, entry?, structural?, base);
            }
        }
        known.or_else(|| resolve_memory_place(function, place_index, instruction, base))
    };

    let check_elem_size = |inferred: &mut Option<u8>, size: u8| -> bool {
        if !matches!(size, 1 | 2 | 4) {
            return false;
        }
        if let Some(prev) = *inferred {
            prev == size
        } else {
            *inferred = Some(size);
            true
        }
    };

    let shift_for_size = |size: u8| -> Option<u8> {
        match size {
            1 => Some(0),
            2 => Some(1),
            4 => Some(2),
            _ => None,
        }
    };

    // The original header executes only on the scalar path. A broadcast must
    // read a stable register already available at the vector preheader.
    let invariant = |source: VirtualRegisterId| -> Option<UniformScalar> {
        let classes = broadcast_classes?;
        let register = function.virtual_registers.get(source.0 as usize)?;
        if source == iv
            || loop_defs.contains(&source)
            || header
                .instructions
                .iter()
                .any(|inst| inst.vreg_defs().any(|id| id == source))
        {
            return None;
        }
        match register.scalar_type {
            ScalarType::Integer(_) | ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
                if register.class == classes.gpr =>
            {
                Some(UniformScalar::Gpr(source))
            }
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
                if Some(register.class) == classes.float32 =>
            {
                Some(UniformScalar::Float32(source))
            }
            _ => None,
        }
    };
    let live_in = |source: VirtualRegisterId| -> Option<VirtualRegisterId> {
        let UniformScalar::Gpr(register) = invariant(source)? else {
            return None;
        };
        matches!(
            function.virtual_registers[register.0 as usize].scalar_type,
            ScalarType::Integer(_)
        )
        .then_some(register)
    };

    // The scalar body retains its original logical work sites. A physical
    // vector operation cannot discharge a proof or settle unrelated work.
    let can_pack = |instruction: &SelectedInstruction| {
        !instruction.provenance.has_any_obligations()
            && instruction.provenance.work_settles_only_claimed_sites()
    };
    let body_ok: Option<()> = (|| {
        if let Some((mode, _)) = scale_word.and_then(|scale| scale.when)
            && (mode == iv
                || loop_defs.contains(&mode)
                || header
                    .instructions
                    .iter()
                    .any(|inst| inst.vreg_defs().any(|id| id == mode)))
        {
            return None;
        }
        for &bid in loop_blocks {
            if diamond
                .as_ref()
                .is_some_and(|choice| choice.adjusted == bid)
            {
                continue;
            }
            let block = cfg_index.block(function, bid)?;
            let mut instructions = block.instructions.iter();
            while let Some(inst) = instructions.next() {
                // The packed addresses all use the iteration's entry index.
                if iv_updated_in_place && inst.vreg_uses().any(|used| used == iv) {
                    return None;
                }
                match inst.kind {
                    // 1. CopyI64: track iv aliases, iv backedge update, or transparent value copy.
                    SelectedInstructionKind::CopyI64 => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if dst == iv {
                            if iv_incremented_to == Some(src) && !iv_updated_in_place {
                                iv_updated_in_place = true;
                                continue;
                            }
                            return None;
                        }
                        if signed_word == Some(src) {
                            signed_word = Some(dst);
                        }
                        if iv_aliases.contains(&src) {
                            iv_aliases.insert(dst);
                        } else if iv_incremented_to == Some(src) {
                            iv_incremented_to = Some(dst);
                        } else if let Some((masked, source)) = masked_count
                            && src == masked
                        {
                            // A fixed count register (CL on x86) can require a copy.
                            // Preserve both the width and the original invariant.
                            masked_count = Some((dst, source));
                        } else if let Some(&node) = dag_of.get(&src) {
                            dag_of.insert(dst, node);
                        } else if let Some(&entry) = desc_loads.get(&src) {
                            desc_loads.insert(dst, entry);
                        } else if let Some(&entry) = indexed_addr.get(&src) {
                            indexed_addr.insert(dst, entry);
                        } else if let Some(&entry) = slot_ptr_vregs.get(&src) {
                            slot_ptr_vregs.insert(dst, entry);
                        } else if let Some(&value) = uniform.get(&src) {
                            uniform.insert(dst, value);
                        } else if !loop_defs.contains(&src) {
                            if let Some(original) = invariant(src) {
                                uniform.insert(dst, original);
                            }
                        } else {
                            return None;
                        }
                    }

                    SelectedInstructionKind::MaterializeScalarFloatImmediate {
                        format: IeeeFloatFormat::Binary32,
                        bits,
                    } => {
                        broadcast_classes?;
                        let [output] = inst.operands.as_slice() else {
                            return None;
                        };
                        if !can_pack(inst) {
                            return None;
                        }
                        uniform.insert(output.virtual_register, UniformScalar::Literal(bits));
                    }

                    // 2. MaterializeI64: track constants (e.g. `1` for `i + 1` or element-ref meta tags).
                    SelectedInstructionKind::MaterializeI64 { value } => {
                        if inst.operands.len() != 1 {
                            return None;
                        }
                        let dst = inst.operands[0].virtual_register;
                        let val = match value {
                            IntegerValue::Unsigned(v) => u64::try_from(v).ok()?,
                            IntegerValue::Signed(v) if v >= 0 => u64::try_from(v).ok()?,
                            IntegerValue::Signed(v) => {
                                broadcast_classes?;
                                i64::try_from(v).ok()? as u64
                            }
                        };
                        uniform.insert(dst, UniformScalar::Literal(val));
                    }

                    // 3. Descriptor base pointer load (`ptr = Load64 { byte_offset: 0 }(desc)`)
                    //    OR reload from a loop-local element-ref slot pointer (`Load64 { 0 }(slot_ptr)`).
                    SelectedInstructionKind::Load64 { byte_offset: 0 } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(local, 0)) = slot_ptr_vregs.get(&src) {
                            let entry = *local_slot_addr.get(&local)?;
                            indexed_addr.insert(dst, entry);
                            continue;
                        }
                        if loop_defs.contains(&src) || src == iv {
                            return None;
                        }
                        let base = BasePointerSource::Descriptor { desc_vreg: src };
                        let place = resolve_memory_place(function, place_index, inst.id, base);
                        desc_loads.insert(dst, (base, place));
                    }

                    // 4. Induction variable increment (`i + 1`).
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if iv_aliases.contains(&src) {
                            if dst == iv {
                                if iv_updated_in_place {
                                    return None;
                                }
                                iv_updated_in_place = true;
                            } else if iv_incremented_to.is_none() {
                                iv_incremented_to = Some(dst);
                            } else {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let is_one = matches!(
                            immediate,
                            IntegerValue::Unsigned(1) | IntegerValue::Signed(1)
                        );
                        if is_one && iv_aliases.contains(&src) {
                            if dst == iv {
                                if iv_updated_in_place {
                                    return None;
                                }
                                iv_updated_in_place = true;
                            } else if iv_incremented_to.is_none() {
                                iv_incremented_to = Some(dst);
                            } else {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }

                    // 5. Index scaling (`iv << shift`).
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if matches!(shift, 1 | 2)
                            && inst.operands.len() == 2
                            && iv_aliases.contains(&inst.operands[0].virtual_register) =>
                    {
                        scaled_iv.insert(inst.operands[1].virtual_register, shift);
                    }

                    // 6. Address arithmetic (`base + (iv << shift)`).
                    SelectedInstructionKind::AddShiftedLeftI64 { shift }
                        if matches!(shift, 1 | 2) && inst.operands.len() == 3 =>
                    {
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, place) = resolve_base(base_reg, &desc_loads)?;
                        indexed_addr.insert(dst, (base, place, shift));
                    }
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::Add,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift,
                    } if matches!(shift, 1 | 2) && inst.operands.len() == 3 => {
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, place) = resolve_base(base_reg, &desc_loads)?;
                        indexed_addr.insert(dst, (base, place, shift));
                    }
                    SelectedInstructionKind::ByteViewAddress if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some((base, place, shift)) = match_base_plus_index(
                            lhs,
                            rhs,
                            &iv_aliases,
                            &scaled_iv,
                            &desc_loads,
                            &loop_defs,
                            iv,
                        ) {
                            indexed_addr.insert(dst, (base, place, shift));
                        } else {
                            return None;
                        }
                    }

                    // 7. Loop-local dead element-reference stack slot addressing, writes, and reads.
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && inst.operands.len() == 1 =>
                    {
                        slot_ptr_vregs
                            .insert(inst.operands[0].virtual_register, (local, byte_offset));
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset: 0,
                    } if recurrence.is_some()
                        && inst
                            .operands
                            .first()
                            .is_some_and(|value| bases.forwards(local, value.virtual_register)) => {
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && !inst.operands.is_empty() =>
                    {
                        let val = inst.operands[0].virtual_register;
                        if byte_offset == 0 {
                            let entry = *indexed_addr.get(&val)?;
                            local_slot_addr.insert(local, entry);
                        } else if byte_offset == 8
                            && matches!(uniform.get(&val), Some(UniformScalar::Literal(_)))
                        {
                            // Metadata word of temporary element-reference descriptor — dead outside loop.
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 8,
                    } if inst.operands.len() == 2
                        && slot_ptr_vregs.contains_key(&inst.operands[0].virtual_register) =>
                    {
                        let (local, base_off) =
                            *slot_ptr_vregs.get(&inst.operands[0].virtual_register)?;
                        let total_off = base_off.checked_add(byte_offset)?;
                        let val = inst.operands[1].virtual_register;
                        if total_off == 0 {
                            let entry = *indexed_addr.get(&val)?;
                            local_slot_addr.insert(local, entry);
                        } else if total_off == 8
                            && matches!(uniform.get(&val), Some(UniformScalar::Literal(_)))
                        {
                            // Metadata word of temporary element-reference descriptor — dead outside loop.
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset: 0,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && inst.operands.len() == 1 =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        let entry = *local_slot_addr.get(&local)?;
                        indexed_addr.insert(dst, entry);
                    }

                    // 8. Unit-stride element loads. The width comes from the
                    // transfer even when the result is already sign-extended.
                    kind if unit_stride_load_bytes(kind, promoted).is_some() => {
                        let lane_bytes = unit_stride_load_bytes(kind, promoted)?;
                        if let Some(width) = widening {
                            if store_info.is_some() || lane_bytes > width {
                                return None;
                            }
                        } else if !check_elem_size(&mut inferred_elem_size, lane_bytes) {
                            return None;
                        }
                        let (base, known_place, result) = match (kind, inst.operands.as_slice()) {
                            (
                                SelectedInstructionKind::Load8 { .. }
                                | SelectedInstructionKind::Load16 { .. }
                                | SelectedInstructionKind::Load32 { .. },
                                [address, result],
                            ) => {
                                let (base, place, shift) =
                                    *indexed_addr.get(&address.virtual_register)?;
                                if Some(shift) != shift_for_size(lane_bytes) {
                                    return None;
                                }
                                (base, place, result)
                            }
                            (_, [pointer, index, result]) => {
                                if !iv_aliases.contains(&index.virtual_register) {
                                    let (source_index, offset) = offset_index?;
                                    if source_index != index.virtual_register
                                        || !matches!(
                                            kind,
                                            SelectedInstructionKind::LoadIndexed {
                                                byte_size: 4,
                                                ..
                                            }
                                        )
                                    {
                                        return None;
                                    }
                                    source_offset = Some(offset);
                                }
                                let (base, place) =
                                    resolve_base(pointer.virtual_register, &desc_loads)?;
                                (base, place, result)
                            }
                            _ => return None,
                        };
                        if can_narrow
                            && matches!(
                                kind,
                                SelectedInstructionKind::LoadIndexed {
                                    byte_size: 4,
                                    signed: true,
                                    ..
                                }
                            )
                        {
                            signed_word = Some(result.virtual_register);
                        }
                        let base = match kind {
                            SelectedInstructionKind::LoadIndexed { byte_offset, .. } => {
                                base.indexed_field(byte_offset)?
                            }
                            _ => base,
                        };
                        let place = access_place(base, known_place, inst.id)?;
                        dag.push(VecDagNode::Load {
                            lane_bytes,
                            base,
                            place,
                            instruction: inst.id,
                        });
                        dag_of.insert(
                            result.virtual_register,
                            widening::load(&mut dag, kind, lane_bytes, widening)?,
                        );
                    }

                    // 9. Transparent extensions and float register bridges.
                    SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ExtendIntegerWord(_)
                    | SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::Float32ToBits
                    | SelectedInstructionKind::PackedFromGpr64ZeroExtend
                    | SelectedInstructionKind::PackedToGpr64
                    | SelectedInstructionKind::CopyFloat64
                    | SelectedInstructionKind::Float64ToVector128
                    | SelectedInstructionKind::Vector128ToFloat64 => {
                        // An extension may discard high bits of a wider lane.
                        // Only erase it if it preserves all bits being stored.
                        let preserved = match inst.kind {
                            SelectedInstructionKind::ZeroExtendU8
                            | SelectedInstructionKind::SignExtendI8 => 8,
                            SelectedInstructionKind::ZeroExtendU16
                            | SelectedInstructionKind::SignExtendI16 => 16,
                            SelectedInstructionKind::ExtendIntegerWord(extension) => {
                                extension.bits()
                            }
                            _ => 32,
                        };
                        let [input, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        // Scalar selection can bridge the same invariant between a
                        // GPR and an FP register inside the loop. Follow only raw
                        // bit transfers, never a conversion or an induction value.
                        if matches!(
                            inst.kind,
                            SelectedInstructionKind::BitsToFloat32
                                | SelectedInstructionKind::Float32ToBits
                                | SelectedInstructionKind::CopyFloat64
                        ) && !dag_of.contains_key(&input.virtual_register)
                        {
                            broadcast_classes?;
                            if !can_pack(inst) {
                                return None;
                            }
                            let source = uniform
                                .get(&input.virtual_register)
                                .copied()
                                .or_else(|| invariant(input.virtual_register))?;
                            uniform.insert(output.virtual_register, source);
                            continue;
                        }
                        let mut node = *dag_of.get(&input.virtual_register)?;
                        if preserved < inferred_elem_size? * 8 {
                            if widening.is_some() {
                                let normalized = widening::normalize(
                                    &mut dag,
                                    node,
                                    preserved,
                                    signed_lane_width(inst.kind).is_some(),
                                )?;
                                dag_of.insert(output.virtual_register, normalized);
                                continue;
                            }
                            if !promoted || inferred_elem_size != Some(4) {
                                return None;
                            }
                            let shift = 32 - signed_lane_width(inst.kind)?;
                            constraints.keys.packed_shift_left_u32x4_reg?;
                            constraints.keys.packed_shift_right_i32x4_reg?;
                            dag.push(VecDagNode::SignExtend { input: node, shift });
                            node = dag.len() - 1;
                            saw_int_op = true;
                        }
                        dag_of.insert(output.virtual_register, node);
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2
                            && inferred_elem_size
                                .is_some_and(|e| u16::from(width) == u16::from(e) * 8) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let node = *dag_of.get(&src)?;
                        dag_of.insert(dst, node);
                    }

                    SelectedInstructionKind::AddressOffset { .. }
                        if can_narrow && scale_word.is_none() && clamped.is_none() =>
                    {
                        let input = signed_word?;
                        let (scale, result) = saturating::Scale::parse(
                            input,
                            inst,
                            instructions.next()?,
                            instructions.next()?,
                        )?;
                        scale_word = Some(scale);
                        signed_word = Some(result);
                        dag_of.insert(result, *dag_of.get(&input)?);
                    }
                    SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Immediate { .. }
                    | SelectedInstructionKind::CompareI64Zero
                        if can_narrow && clamped.is_none() =>
                    {
                        let input = signed_word?;
                        let literal = |register| {
                            if let Some(UniformScalar::Literal(value)) = uniform.get(&register) {
                                return Some(*value as i64);
                            }
                            saturating::constant(entry?, live_in(register)?)
                        };
                        let (result, range) =
                            saturating::clamp(input, inst, &mut instructions, literal)?;
                        clamped = Some((result, range, *dag_of.get(&input)?));
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width } if widening.is_some() => {
                        let [input, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        let node = *dag_of.get(&input.virtual_register)?;
                        let normalized = widening::normalize(&mut dag, node, width, false)?;
                        dag_of.insert(output.virtual_register, normalized);
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width: 5 } if can_narrow => {
                        let [input, result] = inst.operands.as_slice() else {
                            return None;
                        };
                        masked_count =
                            Some((result.virtual_register, live_in(input.virtual_register)?));
                    }
                    SelectedInstructionKind::WrappingShiftLeftI64 if can_narrow => {
                        let [input, amount, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        let count = amount.virtual_register;
                        let shift = if let Some((masked, source)) = masked_count
                            && masked == count
                        {
                            WordShift::LowFiveBits(source)
                        } else {
                            let register = match uniform.get(&count) {
                                Some(UniformScalar::Gpr(original)) => *original,
                                _ => live_in(count)?,
                            };
                            let definition = entry?
                                .instructions
                                .iter()
                                .rev()
                                .find(|inst| inst.vreg_defs().any(|id| id == register))?;
                            if !matches!(
                                definition.kind,
                                SelectedInstructionKind::BitwiseAndI64Mask { width: 5 }
                            ) {
                                return None;
                            }
                            WordShift::Masked(register)
                        };
                        constraints.keys.packed_shift_lanes_i16x8_reg?;
                        constraints.keys.packed_broadcast_gpr?;
                        let input_node = *dag_of.get(&input.virtual_register)?;
                        if shifted_word
                            .replace((output.virtual_register, input_node, shift))
                            .is_some()
                        {
                            return None;
                        }
                    }

                    // Separate induction and address arithmetic before resolving
                    // element inputs. A uniform value cannot establish a lane width.
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::WrappingSubtractI64
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                    | SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                    | SelectedInstructionKind::BitwiseAndI64
                    | SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | SelectedInstructionKind::ScalarFloatBinaryReg { .. } => {
                        let [left, right, result] = inst.operands.as_slice() else {
                            return None;
                        };
                        let lhs = left.virtual_register;
                        let rhs = right.virtual_register;
                        let dst = result.virtual_register;
                        if matches!(
                            inst.kind,
                            SelectedInstructionKind::WrappingAddI64
                                | SelectedInstructionKind::ExactAddI64 { .. }
                        ) {
                            // Case A: `iv + 1`
                            if (iv_aliases.contains(&lhs)
                                && uniform.get(&rhs) == Some(&UniformScalar::Literal(1)))
                                || (iv_aliases.contains(&rhs)
                                    && uniform.get(&lhs) == Some(&UniformScalar::Literal(1)))
                            {
                                if dst == iv {
                                    if iv_updated_in_place {
                                        return None;
                                    }
                                    iv_updated_in_place = true;
                                } else if iv_incremented_to.is_none() {
                                    iv_incremented_to = Some(dst);
                                } else {
                                    return None;
                                }
                                continue;
                            }
                            // Only an exact addition proves contiguous source indices
                            // across the group. A wrapping offset could cross zero.
                            if can_narrow
                                && matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. })
                                && (iv_aliases.contains(&lhs) || iv_aliases.contains(&rhs))
                            {
                                let offset = if iv_aliases.contains(&lhs) { rhs } else { lhs };
                                if offset_index.replace((dst, live_in(offset)?)).is_some() {
                                    return None;
                                }
                                continue;
                            }
                            // Case B: address calculation `base + iv` or `base + (iv << shift)`
                            if let Some((base, place, shift)) = match_base_plus_index(
                                lhs,
                                rhs,
                                &iv_aliases,
                                &scaled_iv,
                                &desc_loads,
                                &loop_defs,
                                iv,
                            ) {
                                indexed_addr.insert(dst, (base, place, shift));
                                continue;
                            }
                        }
                        if let Some(sum) = recurrence {
                            if inst.id == sum.update {
                                let term = *dag_of.get(&sum.term)?;
                                reduction_root = Some(term);
                                dag_of.insert(dst, term);
                                continue;
                            }
                            // Address and induction additions have already been consumed.
                            // Do not turn an exact or trapping product into an MLA.
                            if inst.kind != SelectedInstructionKind::WrappingMultiplyI64
                                || inst.provenance.has_any_obligations()
                            {
                                return None;
                            }
                        }
                        // A product followed by an addition has two rounding
                        // points. Keep two ordered nodes even for a uniform factor.
                        let op = match inst.kind {
                            SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                            | SelectedInstructionKind::ScalarFloatBinaryReg { form } => {
                                if form.format != IeeeFloatFormat::Binary32
                                    || inferred_elem_size != Some(4)
                                    || !can_pack(inst)
                                {
                                    return None;
                                }
                                saw_float_op = true;
                                match form.operation {
                                    IeeeFloatArithmeticOperation::Add => VectorBinaryOp::AddF32x4,
                                    IeeeFloatArithmeticOperation::Subtract => {
                                        VectorBinaryOp::SubF32x4
                                    }
                                    IeeeFloatArithmeticOperation::Multiply => {
                                        VectorBinaryOp::MulF32x4
                                    }
                                    _ => return None,
                                }
                            }
                            _ => {
                                saw_int_op = true;
                                VectorBinaryOp::integer(inst.kind, inferred_elem_size?)?
                            }
                        };
                        let (left, right) = match (dag_of.get(&lhs), dag_of.get(&rhs)) {
                            (Some(&left), Some(&right)) => (left, right),
                            (None, None) => return None,
                            (left, right) => {
                                broadcast_classes?;
                                if (saw_float_op && !neon)
                                    || !can_pack(inst)
                                    || !matches!(
                                        inst.kind,
                                        SelectedInstructionKind::WrappingAddI64
                                            | SelectedInstructionKind::WrappingSubtractI64
                                            | SelectedInstructionKind::WrappingMultiplyI64
                                            | SelectedInstructionKind::BitwiseAndI64
                                            | SelectedInstructionKind::BitwiseOrI64
                                            | SelectedInstructionKind::BitwiseXorI64
                                            | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                                            | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
                                    )
                                {
                                    return None;
                                }
                                let scalar = if left.is_none() { lhs } else { rhs };
                                if iv_aliases.contains(&scalar) {
                                    return None;
                                }
                                let source = match uniform.get(&scalar) {
                                    Some(&value) => value,
                                    None => invariant(scalar)?,
                                };
                                let broadcast = if let Some(&index) = broadcasts.get(&source) {
                                    index
                                } else {
                                    let index = dag.len();
                                    dag.push(VecDagNode::Broadcast(source));
                                    broadcasts.insert(source, index);
                                    index
                                };
                                (
                                    left.copied().unwrap_or(broadcast),
                                    right.copied().unwrap_or(broadcast),
                                )
                            }
                        };
                        dag_of.insert(dst, dag.len());
                        dag.push(VecDagNode::Binary {
                            op,
                            lhs: left,
                            rhs: right,
                        });
                    }

                    // 12. Single unit-stride element store.
                    SelectedInstructionKind::StoreIndexed {
                        byte_offset,
                        byte_size,
                        scale,
                    } if (byte_offset == 0 || promoted && byte_offset > 0)
                        && byte_size == scale
                        && matches!(byte_size, 1 | 2 | 4) =>
                    {
                        if store_info.is_some() || inst.operands.len() != 3 {
                            return None;
                        }
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let val_reg = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, desc_place) = resolve_base(base_reg, &desc_loads)?;
                        let base = base.indexed_field(byte_offset)?;
                        let narrowing = can_narrow
                            && matches!(byte_size, 1 | 2)
                            && inferred_elem_size == Some(4);
                        let place = if narrowing {
                            place_index.mixed_width_parameter(
                                function,
                                entry?,
                                structural?,
                                base,
                            )?
                        } else {
                            access_place(base, desc_place, inst.id)?
                        };
                        let val_node = if narrowing {
                            let (node, conversion) = if let Some((result, range, node)) = clamped {
                                if result != val_reg
                                    || byte_size != range.bytes()
                                    || shifted_word.is_some()
                                    || scale_word.is_some_and(|scale| !scale.supported(constraints))
                                {
                                    return None;
                                }
                                constraints
                                    .keys
                                    .packed_narrow_i32x4_to_i16x4_saturating_reg?;
                                if byte_size == 1 {
                                    constraints
                                        .keys
                                        .packed_narrow_i16x8_to_u8x8_saturating_reg?;
                                    constraints.keys.packed_store32_indexed?;
                                }
                                (node, NarrowConversion::Saturating(range, scale_word))
                            } else {
                                if byte_size != 2 || scale_word.is_some() {
                                    return None;
                                }
                                constraints.keys.packed_narrow_i32x4_to_i16x4_wrapping_reg?;
                                match shifted_word {
                                    Some((result, node, shift)) if result == val_reg => {
                                        (node, NarrowConversion::Wrapping(Some(shift)))
                                    }
                                    None => {
                                        (*dag_of.get(&val_reg)?, NarrowConversion::Wrapping(None))
                                    }
                                    _ => return None,
                                }
                            };
                            if byte_size == 2 {
                                constraints.keys.packed_store64_indexed?;
                            }
                            let [
                                VecDagNode::Load {
                                    base: source,
                                    place: source_place,
                                    ..
                                },
                            ] = dag.as_mut_slice()
                            else {
                                return None;
                            };
                            let (origin, source_displacement) =
                                place_index.projected_parameter(function, source.root_vreg())?;
                            *source_place = origin;
                            narrow = Some(NarrowStore {
                                source: *source,
                                source_displacement,
                                source_offset,
                                conversion,
                            });
                            node
                        } else {
                            if !check_elem_size(&mut inferred_elem_size, byte_size) {
                                return None;
                            }
                            *dag_of.get(&val_reg)?
                        };
                        store_info = Some((base, place, val_node, byte_size, inst.id));
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } if matches!(byte_size, 1 | 2 | 4) && (byte_offset == 0 || promoted) => {
                        if store_info.is_some() || inst.operands.len() != 2 {
                            return None;
                        }
                        if !check_elem_size(&mut inferred_elem_size, byte_size) {
                            return None;
                        }
                        let addr = inst.operands[0].virtual_register;
                        let val_reg = inst.operands[1].virtual_register;
                        let (base, addr_place, shift) = *indexed_addr.get(&addr)?;
                        let base = if byte_offset != 0 {
                            constraints.keys.address_offset?;
                            let BasePointerSource::Direct { ptr_vreg } = base else {
                                return None;
                            };
                            BasePointerSource::Field {
                                root: ptr_vreg,
                                byte_offset,
                            }
                        } else {
                            base
                        };
                        if Some(shift) != shift_for_size(byte_size) {
                            return None;
                        }
                        let place = access_place(base, addr_place, inst.id)?;
                        let val_node = *dag_of.get(&val_reg)?;
                        store_info = Some((base, place, val_node, byte_size, inst.id));
                    }

                    // Anything else (calls, traps, atomics, barriers, unknown ops): fail closed!
                    _ => return None,
                }
            }
        }
        Some(())
    })();
    if body_ok.is_none() {
        return Err("body_inst_rejected");
    }

    // Only the induction and the proved sum may change on the backedge.
    for binding in backedge_bindings {
        if let selected_instructions::SelectedValueTransport::Registers {
            parameter,
            argument,
        } = binding.transport
        {
            if parameter == iv {
                if iv_incremented_to == Some(argument) && !iv_updated_in_place {
                    iv_updated_in_place = true;
                } else {
                    return Err("backedge_iv_mismatch");
                }
            } else if parameter != argument && recurrence.is_none() {
                return Err("extra_loop_carried_param");
            } else if recurrence.is_some() && loop_defs.contains(&parameter) {
                return Err("redefined_reduction_parameter");
            }
        }
    }

    // Both output forms require exactly one unit increment.
    if !iv_updated_in_place {
        return Err("iv_not_updated_in_place");
    }
    // Pick a valid `OperationId` for `SelectedBlockOrigin::Operation` / `OperationContinuation`.
    let owner_op = header
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&header.terminator)))
        .chain(loop_blocks.iter().flat_map(|&bid| {
            cfg_index
                .block(function, bid)
                .into_iter()
                .flat_map(|block| block.instructions.iter())
        }))
        .find_map(|inst| inst.provenance.operations.first().copied())
        .ok_or("no_owner_op")?;

    let candidate = |domain, output, dag, root| VectorizableLoop {
        header_block: header.id,
        latch: loop_blocks[loop_blocks.len() - 1],
        header_src_block,
        owner_op,
        iv,
        limit,
        domain,
        output,
        dag,
        root,
        narrow,
        widening: widening.is_some(),
    };
    if let Some(sum) = recurrence {
        if inferred_elem_size != Some(4) || saw_float_op || store_info.is_some() {
            return Err("not_a_word_sum");
        }
        let (root, reduction) = sum
            .finish(
                &mut dag,
                reduction_root.ok_or("no_sum")?,
                constraints,
                header,
                reloads,
            )
            .ok_or("unsupported_reduction")?;
        return Ok(candidate(
            ElementDomain::Int { elem_size: 4 },
            LoopOutput::Reduce(reduction),
            dag,
            root,
        ));
    }
    let (dst_base, dst_place, store_root, store_size, store_instruction) =
        store_info.ok_or("no_store")?;
    if narrow.is_none()
        && (offset_index.is_some()
            || masked_count.is_some()
            || shifted_word.is_some()
            || clamped.is_some()
            || scale_word.is_some())
    {
        return Err("requires_narrow_store");
    }
    if let Some(narrow) = narrow
        && (dag.len() != 1
            || store_root != 0
            || matches!(dst_base, BasePointerSource::Field { .. })
            || matches!(narrow.source, BasePointerSource::Field { .. }))
    {
        return Err("unproved_narrow_store");
    }
    let elem_size = if narrow.is_some() { 4 } else { store_size };
    if saw_float_op && (saw_int_op || widening.is_some()) {
        return Err("mixed_float_int");
    }
    let domain = if saw_float_op {
        if elem_size != 4 {
            return Err("float_non_4byte");
        }
        ElementDomain::Float32
    } else {
        ElementDomain::Int { elem_size }
    };

    if matches!(limit, LoopLimit::Constant(end) if end < domain.vector_lanes()) {
        return Err("no_complete_vector");
    }

    // A single, disjoint load and store is an identity copy. Its promotion
    // requires the separate vector-copy policy at candidate selection.
    let store_root = if let Some(width) = widening {
        widening::select(&mut dag, store_root, width, constraints).ok_or("unproved_widening")?
    } else {
        store_root
    };
    let mut src_places = Vec::new();
    let mut has_binary_op = false;
    let mut has_signed_map = false;
    for node in &dag {
        match node {
            VecDagNode::Widening(operation) => {
                operation
                    .instruction(constraints)
                    .ok_or("missing_widening_key")?;
            }
            VecDagNode::Load {
                base,
                place,
                instruction,
                lane_bytes,
            } => {
                if widening.is_some() {
                    if *lane_bytes < elem_size
                        && u64::from(*lane_bytes) * domain.vector_lanes() == 8
                        && constraints.keys.packed_load64_zero_extend_indexed.is_none()
                    {
                        return Err("missing_indexed_half_vector_load");
                    }
                    // Every widening load precedes the single store and uses
                    // the unmodified induction index. Only the exact same
                    // address and width may read the old destination lane.
                    if *base == dst_base && *place == dst_place && *lane_bytes == store_size {
                        continue;
                    }
                    if *place == dst_place || base.root_vreg() == dst_base.root_vreg() {
                        return Err("overlapping_widening_input");
                    }
                }
                if narrow.is_some() && *place == dst_place {
                    return Err("overlapping_narrow_store");
                }
                if promoted && *place == dst_place {
                    let load = place_index
                        .access(function, *instruction)
                        .ok_or("missing_read")?;
                    let store = place_index
                        .access(function, store_instruction)
                        .ok_or("missing_write")?;
                    if !disjoint_array_fields(
                        entry.ok_or("missing_entry")?,
                        limit,
                        elem_size,
                        (load, *base),
                        (store, dst_base),
                    ) {
                        return Err("overlapping_or_unknown_fields");
                    }
                } else {
                    if base.root_vreg() == dst_base.root_vreg() {
                        return Err("same_base_vreg");
                    }
                    src_places.push(*place);
                }
            }
            VecDagNode::SignExtend { .. } => has_signed_map = true,
            VecDagNode::Broadcast(_) => {}
            VecDagNode::Binary { op, .. } => {
                op.kind_and_key(constraints).ok_or("missing_simd_key")?;
                has_binary_op = true;
            }
        }
    }
    if promoted && !has_signed_map && narrow.is_none() && widening.is_none() {
        return Err("no_signed_map");
    }
    if widening.is_none()
        && !has_binary_op
        && !has_signed_map
        && !matches!(dag.as_slice(), [VecDagNode::Load { .. }])
    {
        return Err("not_an_identity_copy");
    }

    // Guarantee 1: Stage-03 non-aliasing / disjointness proof.
    if src_places.is_empty() {
        if !promoted
            || !dag
                .iter()
                .any(|node| matches!(node, VecDagNode::Load { .. }))
            || !structural.is_some_and(|contract| {
                contract.parameters.iter().any(|parameter| {
                    parameter.semantic.place == dst_place
                        && parameter_is_exclusive(contract, parameter)
                })
            })
        {
            return Err("nonexclusive_field_base");
        }
    } else if !proves_stage03_disjointness(structural, dst_place, &src_places) {
        return Err("disjointness_unproven");
    }

    Ok(candidate(
        domain,
        LoopOutput::Store {
            base: dst_base,
            place: dst_place,
            instruction: store_instruction,
        },
        dag,
        store_root,
    ))
}

fn match_base_plus_index(
    lhs: VirtualRegisterId,
    rhs: VirtualRegisterId,
    iv_aliases: &VregSet,
    scaled_iv: &VregTable<u8>,
    desc_loads: &VregTable<(BasePointerSource, Option<PlaceId>)>,
    loop_defs: &VregSet,
    iv: VirtualRegisterId,
) -> Option<(BasePointerSource, Option<PlaceId>, u8)> {
    let try_pair = |base_reg: VirtualRegisterId, idx_reg: VirtualRegisterId| {
        let shift = if iv_aliases.contains(&idx_reg) {
            0
        } else {
            *scaled_iv.get(&idx_reg)?
        };
        let (base, place) = if let Some(&entry) = desc_loads.get(&base_reg) {
            entry
        } else if !loop_defs.contains(&base_reg) && base_reg != iv {
            (BasePointerSource::Direct { ptr_vreg: base_reg }, None)
        } else {
            return None;
        };
        Some((base, place, shift))
    };
    try_pair(lhs, rhs).or_else(|| try_pair(rhs, lhs))
}

fn alloc_inst(next_id: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_id);
    *next_id = next_id.saturating_add(1);
    id
}

fn push_vreg(
    function: &mut SelectedFunction,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> Result<VirtualRegisterId, VectorizationError> {
    let id = VirtualRegisterId(
        function
            .virtual_registers
            .len()
            .try_into()
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );
    function.virtual_registers.push(VirtualRegister {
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
    Ok(id)
}

fn transform_loop(
    function: &mut SelectedFunction,
    lp: &VectorizableLoop,
    place_index: &MemoryPlaceIndex,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
    memory: VectorMemory,
    gpr_class: RegisterClassId,
    vector_class: RegisterClassId,
    next_inst_id: &mut u32,
) -> Result<(), VectorizationError> {
    let vector_bytes: u32 = if memory.wide { 32 } else { 16 };
    let vl = u64::from(vector_bytes) / u64::from(lp.domain.elem_size());
    let vec128_class = row(
        catalog,
        constraints
            .keys
            .packed_load_128
            .ok_or(VectorizationError::MalformedLoop)?,
    )?
    .operands[1]
        .class;
    let shift = lp.domain.index_shift();
    let op_prov = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![lp.owner_op],
        edges: Vec::new(),
        work: Vec::new(),
        obligations: Vec::new(),
        values: Vec::new(),
    });

    let u64_ty = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );
    let vec128_ty = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 128)
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );

    let vector_ty = if memory.wide {
        ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 256)
                .map_err(|_| VectorizationError::MalformedLoop)?,
        )
    } else {
        vec128_ty
    };
    let op_cont_edge = |target_block: SelectedBlockId| SelectedSuccessor {
        block: target_block,
        source_target: lp.header_src_block,
        psi_edge: None,
        role: SelectedSuccessorRole::OperationContinuation {
            operation: lp.owner_op,
        },
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Constant bounds admit a single unsigned test at entry and on the
    // backedge. index < end - (lanes - 1) implies index + lanes <= end
    // without ever forming a possibly overflowing index + lanes in the guard.
    // A dynamic bound still needs the initial index < end test before subtraction.
    let needs_remaining = matches!(lp.limit, LoopLimit::Register(_));
    // For mixed widths, bias each base by the starting element once.
    // A single group counter then addresses every transfer at its own scale.
    let group_index = !memory.x86 && (lp.narrow.is_some() || lp.widening);
    let group_shift = vl.trailing_zeros() as u8;
    let byte_output = lp.narrow.is_some_and(NarrowStore::is_byte);
    let single_vector =
        !group_index && matches!(lp.limit, LoopLimit::Constant(end) if end < 2 * vl);
    // AArch64's Q-register addressing can scale an index by 1 or 16, never
    // by 2 or 4. Keep the offset in bytes so every address is base + offset.
    // Byte lanes already use that unit, including on both scalar edges.
    // Only wider lanes need a scale guard and a conversion back on exit.
    let byte_index = !memory.x86
        && !group_index
        && memory.indexed
        && !matches!(lp.limit, LoopLimit::Constant(end) if end > u64::MAX >> shift);
    let advance_bytes =
        byte_index && (!single_vector || matches!(lp.output, LoopOutput::Reduce(_)));
    let scaled_counter = advance_bytes && shift != 0;
    let guard_scale = needs_remaining && scaled_counter;
    let byte_sum = shift == 0 && matches!(lp.output, LoopOutput::Reduce(_));
    let batch = byte_sum
        && !matches!(lp.limit, LoopLimit::Constant(end) if end < absolute_difference::BYTE_BATCH + 16);
    let scalar_header_id = SelectedBlockId(
        function
            .blocks
            .len()
            .try_into()
            .map_err(|_| VectorizationError::MalformedLoop)?,
    );
    let vec_guard_id = SelectedBlockId(scalar_header_id.0 + 1);
    let scale_guard_id = SelectedBlockId(vec_guard_id.0 + u32::from(needs_remaining));
    let vec_preheader_id = SelectedBlockId(scale_guard_id.0 + u32::from(guard_scale));
    let vec_body_id = SelectedBlockId(vec_preheader_id.0 + 1);
    let vector_exit = if scaled_counter || group_index || byte_sum {
        SelectedBlockId(vec_body_id.0 + 1)
    } else {
        scalar_header_id
    };

    let mut header_instructions = Vec::new();
    // Preserve the original bound in the scalar header. Larger fixed cutoffs
    // use a fresh register so an arbitrary u64 need never fit an immediate.
    let constant_limit = |function: &mut SelectedFunction,
                          instructions: &mut Vec<SelectedInstruction>,
                          value: u64,
                          next_inst_id: &mut u32|
     -> Result<LoopLimit, VectorizationError> {
        if value <= 4095 {
            return Ok(LoopLimit::Constant(value));
        }
        let instruction = alloc_inst(next_inst_id);
        let bound = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(value)),
            },
            constraints.keys.materialize_i64,
            &[bound],
            catalog,
            op_prov.clone(),
        )?);
        Ok(LoopLimit::Register(bound))
    };
    let element_cutoff = |end: u64| {
        end.checked_sub(vl - 1)
            .ok_or(VectorizationError::MalformedLoop)
    };
    let cutoff = match lp.limit {
        LoopLimit::Register(_) => lp.limit,
        LoopLimit::Constant(end) => constant_limit(
            function,
            &mut header_instructions,
            element_cutoff(end)?,
            next_inst_id,
        )?,
    };
    let compare_index = |instruction, index, limit| match limit {
        LoopLimit::Register(register) => build_inst(
            instruction,
            SelectedInstructionKind::CompareI64,
            constraints.keys.compare_i64,
            &[index, register],
            catalog,
            op_prov.clone(),
        ),
        LoopLimit::Constant(value) => build_inst(
            instruction,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(u128::from(value)),
            },
            constraints.keys.compare_i64_immediate,
            &[index],
            catalog,
            op_prov.clone(),
        ),
    };
    header_instructions.push(compare_index(alloc_inst(next_inst_id), lp.iv, cutoff)?);
    let header_br = build_inst(
        alloc_inst(next_inst_id),
        SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
        constraints.keys.conditional_branch,
        &[],
        catalog,
        op_prov.clone(),
    )?;
    let new_header_term = SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
        instruction: header_br,
        when_not_less: op_cont_edge(scalar_header_id),
        when_less: op_cont_edge(vec_guard_id),
    };

    let header_mut = function
        .block_mut(lp.header_block)
        .ok_or(VectorizationError::MalformedLoop)?;
    let orig_header_insts = if let LoopOutput::Reduce(sum) = lp.output
        && sum.reloads != 0
    {
        let scalar_test = header_mut.instructions.split_off(sum.reloads);
        header_mut.instructions.extend(header_instructions);
        scalar_test
    } else {
        std::mem::replace(&mut header_mut.instructions, header_instructions)
    };
    let orig_header_term = std::mem::replace(&mut header_mut.terminator, new_header_term);
    let op_origin = SelectedBlockOrigin::Operation {
        source: lp.header_src_block,
        operation: lp.owner_op,
    };
    function.blocks.push(SelectedBlock {
        id: scalar_header_id,
        origin: op_origin,
        instructions: orig_header_insts,
        terminator: orig_header_term,
    });

    // The count can only decrease. Once a promoted loop takes the scalar
    // fallback, it can never regain a full vector. Keep a plain scalar
    // backedge inside that loop instead of retesting every vector guard.
    // Source edges with parameter transfers still need their original target.
    if let Some(SelectedBlock {
        origin: SelectedBlockOrigin::Operation { .. },
        terminator: SelectedTerminator::Jump { successor, .. },
        ..
    }) = function.block_mut(lp.latch)
        && successor.block == lp.header_block
        && successor.bindings.is_empty()
        && successor.structural_bindings.is_empty()
        && successor.structural_case.is_none()
        && successor.work.is_empty()
    {
        successor.block = scalar_header_id;
    }

    // Both uses are dominated by index < end or a complete vector step.
    let compare_remaining = |function: &mut SelectedFunction,
                             instructions: &mut Vec<SelectedInstruction>,
                             limit: VirtualRegisterId,
                             next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        let subtract = alloc_inst(next_inst_id);
        let remaining = push_vreg(function, gpr_class, u64_ty, subtract, 2)?;
        instructions.push(build_inst(
            subtract,
            SelectedInstructionKind::WrappingSubtractI64,
            constraints.keys.subtract_i64,
            &[limit, lp.iv, remaining],
            catalog,
            op_prov.clone(),
        )?);
        instructions.push(build_inst(
            alloc_inst(next_inst_id),
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(u128::from(vl)),
            },
            constraints.keys.compare_i64_immediate,
            &[remaining],
            catalog,
            op_prov.clone(),
        )?);
        Ok(remaining)
    };
    let mut remaining_register = None;
    if let LoopLimit::Register(limit) = lp.limit {
        let mut instructions = Vec::new();
        remaining_register = Some(compare_remaining(
            function,
            &mut instructions,
            limit,
            next_inst_id,
        )?);
        let instruction = build_inst(
            alloc_inst(next_inst_id),
            SelectedInstructionKind::ConditionalBranchU64LessThan,
            constraints.keys.conditional_branch,
            &[],
            catalog,
            op_prov.clone(),
        )?;
        function.blocks.push(SelectedBlock {
            id: vec_guard_id,
            origin: op_origin,
            instructions,
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less: op_cont_edge(scalar_header_id),
                when_not_less: op_cont_edge(scale_guard_id),
            },
        });
    }

    if let LoopLimit::Register(limit) = lp.limit
        && guard_scale
    {
        // A runtime end with high bits set cannot be represented in bytes.
        // Take the untouched scalar path before shifting either operand.
        let mut instructions = Vec::new();
        let overflow = constant_limit(
            function,
            &mut instructions,
            1u64 << (64 - shift),
            next_inst_id,
        )?;
        instructions.push(compare_index(alloc_inst(next_inst_id), limit, overflow)?);
        function.blocks.push(SelectedBlock {
            id: scale_guard_id,
            origin: op_origin,
            instructions,
            terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: build_inst(
                    alloc_inst(next_inst_id),
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    constraints.keys.conditional_branch,
                    &[],
                    catalog,
                    op_prov.clone(),
                )?,
                when_not_less: op_cont_edge(scalar_header_id),
                when_less: op_cont_edge(vec_preheader_id),
            },
        });
    }

    // Set up the byte index only on the path with at least one full vector.
    let mut preheader_insts = Vec::new();
    let to_bytes = |function: &mut SelectedFunction,
                    instructions: &mut Vec<SelectedInstruction>,
                    index,
                    next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        if shift == 0 {
            return Ok(index);
        }
        let instruction = alloc_inst(next_inst_id);
        let offset = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift },
            constraints.keys.extend_integer_word,
            &[index, offset],
            catalog,
            op_prov.clone(),
        )?);
        Ok(offset)
    };
    let materialize = |function: &mut SelectedFunction,
                       instructions: &mut Vec<SelectedInstruction>,
                       value: u64,
                       next_inst_id: &mut u32| {
        let instruction = alloc_inst(next_inst_id);
        let register = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
        instructions.push(build_inst(
            instruction,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(value)),
            },
            constraints.keys.materialize_i64,
            &[register],
            catalog,
            op_prov.clone(),
        )?);
        Ok::<_, VectorizationError>(register)
    };
    let initial_offset = if group_index {
        materialize(function, &mut preheader_insts, 0, next_inst_id)?
    } else if byte_index {
        to_bytes(function, &mut preheader_insts, lp.iv, next_inst_id)?
    } else {
        lp.iv
    };
    // Compare against the first *invalid* vector start. The incoming index
    // need not be a multiple of the lane count, even for a fixed-size array.
    let backedge_cutoff = if group_index || batch {
        // The entry test proved at least one vector remains. Subtract
        // before dividing so that a nonzero start preserves the tail.
        let remaining = match lp.limit {
            LoopLimit::Register(_) => {
                remaining_register.ok_or(VectorizationError::MalformedLoop)?
            }
            LoopLimit::Constant(end) => {
                let end = materialize(function, &mut preheader_insts, end, next_inst_id)?;
                let subtract = alloc_inst(next_inst_id);
                let remaining = push_vreg(function, gpr_class, u64_ty, subtract, 2)?;
                preheader_insts.push(build_inst(
                    subtract,
                    SelectedInstructionKind::WrappingSubtractI64,
                    constraints.keys.subtract_i64,
                    &[end, lp.iv, remaining],
                    catalog,
                    op_prov.clone(),
                )?);
                remaining
            }
        };
        if batch {
            let mut emit = unroll::Emitter {
                function,
                constraints,
                catalog,
                next_id: next_inst_id,
                provenance: op_prov.clone(),
            };
            absolute_difference::byte_cutoff(&mut emit, &mut preheader_insts, lp.iv, remaining)?
        } else {
            let instruction = alloc_inst(next_inst_id);
            let groups = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
            preheader_insts.push(build_inst(
                instruction,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: group_shift },
                constraints.keys.extend_integer_word,
                &[remaining, groups],
                catalog,
                op_prov.clone(),
            )?);
            LoopLimit::Register(groups)
        }
    } else if advance_bytes || (memory.x86 && needs_remaining) {
        match lp.limit {
            LoopLimit::Constant(_) if shift == 0 => cutoff,
            LoopLimit::Constant(end) => constant_limit(
                function,
                &mut preheader_insts,
                element_cutoff(end)? << shift,
                next_inst_id,
            )?,
            LoopLimit::Register(limit) => {
                let subtract = alloc_inst(next_inst_id);
                let bound = push_vreg(function, gpr_class, u64_ty, subtract, 1)?;
                preheader_insts.push(build_inst(
                    subtract,
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(vl - 1)),
                    },
                    constraints.keys.subtract_i64_immediate,
                    &[limit, bound],
                    catalog,
                    op_prov.clone(),
                )?);
                LoopLimit::Register(if memory.x86 {
                    bound
                } else {
                    to_bytes(function, &mut preheader_insts, bound, next_inst_id)?
                })
            }
        }
    } else {
        cutoff
    };
    let step = if group_index {
        1
    } else if advance_bytes {
        16
    } else {
        vl
    };
    let step_register = materialize(function, &mut preheader_insts, step, next_inst_id)?;
    let mut base_ptr_map = SmallMap::new();
    let store_bytes = if byte_output {
        1
    } else if lp.narrow.is_some() {
        2
    } else {
        lp.domain.elem_size()
    };
    let mut needed_bases = Vec::new();
    for node in &lp.dag {
        if let VecDagNode::Load {
            base, lane_bytes, ..
        } = node
            && !needed_bases.contains(&(*base, *lane_bytes))
        {
            needed_bases.push((*base, *lane_bytes));
        }
    }
    if let LoopOutput::Store { base, .. } = lp.output
        && !needed_bases.contains(&(base, store_bytes))
    {
        needed_bases.push((base, store_bytes));
    }
    for (base, lane_bytes) in needed_bases {
        let mut address = match base {
            BasePointerSource::Direct { ptr_vreg } => ptr_vreg,
            BasePointerSource::Field { root, .. } if memory.x86 && base.sib_displacement() != 0 => {
                root
            }
            BasePointerSource::Field { root, byte_offset } => {
                let instruction = alloc_inst(next_inst_id);
                let projected = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                preheader_insts.push(build_inst(
                    instruction,
                    SelectedInstructionKind::AddressOffset { byte_offset },
                    constraints
                        .keys
                        .address_offset
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[root, projected],
                    catalog,
                    op_prov.clone(),
                )?);
                projected
            }
            BasePointerSource::Descriptor { desc_vreg } => {
                let load64_key = constraints
                    .keys
                    .load64
                    .ok_or(VectorizationError::MalformedLoop)?;
                let ld_id = alloc_inst(next_inst_id);
                let ptr_vreg = push_vreg(function, gpr_class, u64_ty, ld_id, 1)?;
                let ld_inst = build_inst(
                    ld_id,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    &[desc_vreg, ptr_vreg],
                    catalog,
                    op_prov.clone(),
                )?;
                preheader_insts.push(ld_inst);
                ptr_vreg
            }
        };
        if group_index || lp.narrow.is_some() {
            let address_shift = lane_bytes.trailing_zeros() as u8;
            let offset = lp
                .narrow
                .filter(|narrow| narrow.source == base)
                .and_then(|narrow| narrow.source_offset);
            for index in offset.into_iter().chain(group_index.then_some(lp.iv)) {
                let instruction = alloc_inst(next_inst_id);
                let adjusted = push_vreg(function, gpr_class, u64_ty, instruction, 2)?;
                preheader_insts.push(build_inst(
                    instruction,
                    if address_shift == 0 {
                        SelectedInstructionKind::WrappingAddI64
                    } else {
                        SelectedInstructionKind::AddShiftedLeftI64 {
                            shift: address_shift,
                        }
                    },
                    constraints.keys.add_i64,
                    &[address, index, adjusted],
                    catalog,
                    op_prov.clone(),
                )?);
                address = adjusted;
            }
        }
        base_ptr_map.insert((base, lane_bytes), address);
    }
    let preheader_jmp_id = alloc_inst(next_inst_id);
    let preheader_jmp = build_inst(
        preheader_jmp_id,
        SelectedInstructionKind::Jump,
        constraints.keys.jump,
        &[],
        catalog,
        op_prov.clone(),
    )?;
    let mut vec_preheader = SelectedBlock {
        id: vec_preheader_id,
        origin: op_origin,
        instructions: preheader_insts,
        terminator: SelectedTerminator::Jump {
            instruction: preheader_jmp,
            successor: op_cont_edge(vec_body_id),
        },
    };

    // Wider offsets that cannot be advanced safely in bytes still share a
    // single element-to-byte conversion per iteration.
    let mut body_insts = Vec::new();
    let byte_off_vreg = if memory.x86 || group_index || byte_index || shift == 0 {
        initial_offset
    } else {
        to_bytes(function, &mut body_insts, lp.iv, next_inst_id)?
    };

    // Select register-offset memory directly while both operands are known.
    // Only x86 can scale a vector access by the scalar element width.
    let scale = if memory.x86 { lp.domain.elem_size() } else { 1 };
    let emit_access = |function: &mut SelectedFunction,
                       instructions: &mut Vec<SelectedInstruction>,
                       base: BasePointerSource,
                       place: PlaceId,
                       original: SelectedInstructionId,
                       lane_bytes: u8,
                       store_value: Option<VirtualRegisterId>,
                       next_inst_id: &mut u32|
     -> Result<VirtualRegisterId, VectorizationError> {
        let base_register = *base_ptr_map
            .get(&(base, lane_bytes))
            .ok_or(VectorizationError::MalformedLoop)?;
        let address = if memory.indexed {
            base_register
        } else {
            let addition = alloc_inst(next_inst_id);
            let address = push_vreg(function, gpr_class, u64_ty, addition, 2)?;
            instructions.push(build_inst(
                addition,
                SelectedInstructionKind::WrappingAddI64,
                constraints.keys.add_i64,
                &[base_register, byte_off_vreg, address],
                catalog,
                op_prov.clone(),
            )?);
            address
        };
        let instruction = alloc_inst(next_inst_id);
        let byte_count = u32::from(lane_bytes) * vl as u32;
        let byte_offset = if memory.x86 {
            base.sib_displacement()
        } else {
            0
        };
        let (value, role, key, kind) = match store_value {
            None if byte_count == 4 || byte_count == 8 => {
                let loaded = push_vreg(function, vec128_class, vec128_ty, instruction, 2)?;
                let (key, kind) = if byte_count == 4 {
                    (
                        memory.load,
                        SelectedInstructionKind::PackedLoad32ZeroExtendIndexed,
                    )
                } else {
                    (
                        constraints
                            .keys
                            .packed_load64_zero_extend_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                        SelectedInstructionKind::PackedLoad64ZeroExtendIndexed {
                            byte_offset: 0,
                            scale: 8,
                        },
                    )
                };
                (loaded, SelectedMemoryAccessRole::ReadPlace, key, kind)
            }
            None => {
                let operand = if memory.indexed { 2 } else { 1 };
                let loaded = push_vreg(function, vector_class, vector_ty, instruction, operand)?;
                let kind = if memory.wide {
                    SelectedInstructionKind::PackedLoad256Indexed { byte_offset, scale }
                } else if memory.indexed {
                    SelectedInstructionKind::PackedLoad128Indexed {
                        byte_offset,
                        scale: if group_index { 16 } else { scale },
                    }
                } else {
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }
                };
                (
                    loaded,
                    SelectedMemoryAccessRole::ReadPlace,
                    memory.load,
                    kind,
                )
            }
            Some(value) if byte_output => (
                value,
                SelectedMemoryAccessRole::WritePlace,
                memory.store,
                SelectedInstructionKind::PackedStore32Indexed,
            ),
            Some(value) if lp.narrow.is_some() && !memory.wide => (
                value,
                SelectedMemoryAccessRole::WritePlace,
                constraints
                    .keys
                    .packed_store64_indexed
                    .ok_or(VectorizationError::MalformedLoop)?,
                SelectedInstructionKind::PackedStore64Indexed {
                    byte_offset: 0,
                    scale: if memory.x86 { 2 } else { 8 },
                },
            ),
            Some(value) => {
                let kind = if memory.wide && lp.narrow.is_none() {
                    SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale }
                } else if memory.indexed {
                    SelectedInstructionKind::PackedStore128Indexed {
                        byte_offset,
                        scale: if group_index {
                            16
                        } else if lp.narrow.is_some() {
                            2
                        } else {
                            scale
                        },
                    }
                } else {
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
                };
                (
                    value,
                    SelectedMemoryAccessRole::WritePlace,
                    memory.store,
                    kind,
                )
            }
        };
        let direct = [address, value];
        let indexed = [address, byte_off_vreg, value];
        instructions.push(build_inst(
            instruction,
            kind,
            key,
            if memory.indexed { &indexed } else { &direct },
            catalog,
            op_prov.clone(),
        )?);
        let byte_offset = match lp.narrow {
            Some(narrow) if store_value.is_none() => narrow.source_displacement,
            Some(_) => 0,
            None => place_index
                .access(function, original)
                .map_or(0, |access| access.byte_offset),
        };
        function.memory_accesses.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Operation(lp.owner_op),
            place,
            byte_offset,
            byte_count,
            role,
        });
        Ok(value)
    };
    let last_use = if memory.x86 || advance_bytes {
        lp.last_uses()
    } else {
        Vec::new()
    };
    let mut dag_vregs: Vec<VirtualRegisterId> = Vec::with_capacity(lp.dag.len());
    for (position, node) in lp.dag.iter().enumerate() {
        match node {
            VecDagNode::SignExtend { input, shift } => {
                // Shift the retained sign bit to bit 31, then replicate it
                // back down each lane. Wrapping preserves the low bits.
                let mut source = dag_vregs[*input];
                for (kind, key) in memory.sign_extension(*shift, constraints) {
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(function, vector_class, vector_ty, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key.ok_or(VectorizationError::MalformedLoop)?,
                        &[source, result],
                        catalog,
                        op_prov.clone(),
                    )?);
                    source = result;
                }
                dag_vregs.push(source);
            }
            VecDagNode::Widening(operation) => {
                let (kind, key) = operation
                    .instruction(constraints)
                    .ok_or(VectorizationError::MalformedLoop)?;
                let mut operation = *operation;
                let inputs = operation.operands();
                let instruction = alloc_inst(next_inst_id);
                let result = push_vreg(
                    function,
                    vec128_class,
                    vec128_ty,
                    instruction,
                    inputs.len() as u16,
                )?;
                let mut operands = [result; 4];
                for (slot, &input) in operands.iter_mut().zip(inputs.iter()) {
                    *slot = dag_vregs[input];
                }
                body_insts.push(build_inst(
                    instruction,
                    kind,
                    key,
                    &operands[..=inputs.len()],
                    catalog,
                    op_prov.clone(),
                )?);
                dag_vregs.push(result);
            }
            VecDagNode::Load {
                base,
                place,
                instruction,
                lane_bytes,
            } => {
                dag_vregs.push(emit_access(
                    function,
                    &mut body_insts,
                    *base,
                    *place,
                    *instruction,
                    *lane_bytes,
                    None,
                    next_inst_id,
                )?);
            }
            VecDagNode::Broadcast(source) => {
                let scalar = match *source {
                    UniformScalar::Gpr(register) => register,
                    UniformScalar::Float32(source) => {
                        // FMOV transfers the original 32 bits, including a NaN
                        // payload or minus zero. DUP and the scalar tail share
                        // this live-in without any numerical conversion.
                        let instruction = alloc_inst(next_inst_id);
                        let bits = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                        vec_preheader.instructions.push(build_inst(
                            instruction,
                            SelectedInstructionKind::Float32ToBits,
                            constraints
                                .keys
                                .float32_to_bits
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[source, bits],
                            catalog,
                            op_prov.clone(),
                        )?);
                        bits
                    }
                    UniformScalar::Literal(bits) => {
                        let instruction = alloc_inst(next_inst_id);
                        let register = push_vreg(function, gpr_class, u64_ty, instruction, 0)?;
                        vec_preheader.instructions.push(build_inst(
                            instruction,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(u128::from(bits)),
                            },
                            constraints.keys.materialize_i64,
                            &[register],
                            catalog,
                            op_prov.clone(),
                        )?);
                        register
                    }
                };
                let instruction = alloc_inst(next_inst_id);
                let vector = push_vreg(function, vector_class, vector_ty, instruction, 1)?;
                let lane_bytes = lp.domain.elem_size();
                let (kind, key) = if memory.wide {
                    (
                        SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes },
                        constraints.keys.packed_load_256,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedBroadcastGpr {
                            lane_bytes,
                            half_width: false,
                        },
                        constraints.keys.packed_broadcast_gpr,
                    )
                };
                vec_preheader.instructions.push(build_inst(
                    instruction,
                    kind,
                    key.ok_or(VectorizationError::MalformedLoop)?,
                    &[scalar, vector],
                    catalog,
                    op_prov.clone(),
                )?);
                dag_vregs.push(vector);
            }
            VecDagNode::Binary { op, lhs, rhs } => {
                let (kind, key) = memory
                    .binary(*op, constraints)
                    .ok_or(VectorizationError::MalformedLoop)?;
                let (left, right, copy) =
                    if matches!(kind, SelectedInstructionKind::PackedSseBinary128Reg { .. }) {
                        x86::destructive_inputs(lp, &last_use, position, *op, *lhs, *rhs)
                    } else {
                        (*lhs, *rhs, false)
                    };
                let mut vlhs = dag_vregs[left];
                let vrhs = dag_vregs[right];
                if copy {
                    let instruction = alloc_inst(next_inst_id);
                    let scratch = push_vreg(function, vector_class, vector_ty, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        SelectedInstructionKind::PackedCopy128Reg,
                        constraints
                            .keys
                            .packed_copy_128_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[vlhs, scratch],
                        catalog,
                        op_prov.clone(),
                    )?);
                    vlhs = scratch;
                }
                let op_id = alloc_inst(next_inst_id);
                let vres = push_vreg(function, vector_class, vector_ty, op_id, 2)?;
                let op_inst = build_inst(
                    op_id,
                    kind,
                    key,
                    &[vlhs, vrhs, vres],
                    catalog,
                    op_prov.clone(),
                )?;
                body_insts.push(op_inst);
                let mut emit = unroll::Emitter {
                    function,
                    constraints,
                    catalog,
                    next_id: next_inst_id,
                    provenance: op_prov.clone(),
                };
                dag_vregs.push(emit.finish_binary(*op, vres, &mut body_insts)?);
            }
        }
    }

    let mut stored = dag_vregs[lp.root];
    if let Some(narrow) = lp.narrow {
        use SelectedInstructionKind as Kind;
        let keys = &constraints.keys;
        let packed = |function: &mut SelectedFunction,
                      instructions: &mut Vec<SelectedInstruction>,
                      kind,
                      key: Option<RegisterConstraintKey>,
                      inputs: &[VirtualRegisterId],
                      next_id: &mut u32| {
            let instruction = alloc_inst(next_id);
            let result = push_vreg(
                function,
                vec128_class,
                vec128_ty,
                instruction,
                inputs.len() as u16,
            )?;
            let mut operands = [result; 4];
            operands[..inputs.len()].copy_from_slice(inputs);
            instructions.push(build_inst(
                instruction,
                kind,
                key.ok_or(VectorizationError::MalformedLoop)?,
                &operands[..=inputs.len()],
                catalog,
                op_prov.clone(),
            )?);
            Ok::<_, VectorizationError>(result)
        };
        let (kind, key) = match narrow.conversion {
            NarrowConversion::Saturating(..) => (
                Kind::PackedNarrowI32x4ToI16x4SaturatingReg,
                keys.packed_narrow_i32x4_to_i16x4_saturating_reg,
            ),
            NarrowConversion::Wrapping(_) if memory.wide => {
                // PACKSSDW is exact only after every low halfword was sign extended.
                // Packing a duplicate input and restoring linear order puts all
                // eight original low halves in the first XMM lane.
                for (kind, key) in memory.sign_extension(16, constraints) {
                    let instruction = alloc_inst(next_inst_id);
                    let result = push_vreg(function, vector_class, vector_ty, instruction, 1)?;
                    body_insts.push(build_inst(
                        instruction,
                        kind,
                        key.ok_or(VectorizationError::MalformedLoop)?,
                        &[stored, result],
                        catalog,
                        op_prov.clone(),
                    )?);
                    stored = result;
                }
                let instruction = alloc_inst(next_inst_id);
                let packed = push_vreg(function, vector_class, vector_ty, instruction, 2)?;
                body_insts.push(build_inst(
                    instruction,
                    Kind::PackedPackI32x8ToI16x16Reg,
                    keys.packed_add_f32x8_reg
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[stored, stored, packed],
                    catalog,
                    op_prov.clone(),
                )?);
                stored = packed;
                (
                    Kind::PackedExtractLow128Of256Reg,
                    keys.packed_extract_128_of_256_reg,
                )
            }
            NarrowConversion::Wrapping(_) => (
                Kind::PackedNarrowI32x4ToI16x4WrappingReg,
                keys.packed_narrow_i32x4_to_i16x4_wrapping_reg,
            ),
        };
        if let NarrowConversion::Saturating(_, Some(scale)) = narrow.conversion {
            let preheader = &mut vec_preheader.instructions;
            let broadcast = Kind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            };
            let bias = materialize(function, preheader, u64::from(scale.bias), next_inst_id)?;
            let bias = packed(
                function,
                preheader,
                broadcast,
                keys.packed_broadcast_gpr,
                &[bias],
                next_inst_id,
            )?;
            let sum = packed(
                function,
                &mut body_insts,
                Kind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg,
                &[stored, bias],
                next_inst_id,
            )?;
            let adjusted = packed(
                function,
                &mut body_insts,
                Kind::PackedShiftRightArithmeticI32x4Reg { count: scale.shift },
                keys.packed_shift_right_i32x4_reg,
                &[sum],
                next_inst_id,
            )?;
            stored = if let Some((mode, when_nonzero)) = scale.when {
                // The scalar branch tests the whole register. Form its mask
                // once, without assuming the input is a canonical Boolean.
                let all = materialize(function, preheader, u64::MAX, next_inst_id)?;
                preheader.push(build_inst(
                    alloc_inst(next_inst_id),
                    Kind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[mode],
                    catalog,
                    op_prov.clone(),
                )?);
                let instruction = alloc_inst(next_inst_id);
                let mask = push_vreg(function, gpr_class, u64_ty, instruction, 2)?;
                let condition = if when_nonzero {
                    selected_instructions::SelectI64Condition::NotEqual
                } else {
                    selected_instructions::SelectI64Condition::Equal
                };
                preheader.push(build_inst(
                    instruction,
                    Kind::SelectI64 { condition },
                    keys.select_i64.ok_or(VectorizationError::MalformedLoop)?,
                    &[all, initial_offset, mask],
                    catalog,
                    op_prov.clone(),
                )?);
                let mask = packed(
                    function,
                    preheader,
                    broadcast,
                    keys.packed_broadcast_gpr,
                    &[mask],
                    next_inst_id,
                )?;
                packed(
                    function,
                    &mut body_insts,
                    Kind::PackedBitSelectI16x8Reg,
                    keys.packed_bit_select_i16x8_reg,
                    &[mask, adjusted, stored],
                    next_inst_id,
                )?
            } else {
                adjusted
            };
        }
        stored = packed(
            function,
            &mut body_insts,
            kind,
            key,
            &[stored],
            next_inst_id,
        )?;
        if byte_output {
            // Clamping to i16 first preserves the entire unsigned byte range.
            stored = packed(
                function,
                &mut body_insts,
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
                keys.packed_narrow_i16x8_to_u8x8_saturating_reg,
                &[stored],
                next_inst_id,
            )?;
        }
        // Low16(value << count) equals Low16(Low16(value) << count).
        // SSHL and PSLLW zero a halfword for counts 16..31. Masking to four
        // bits here would incorrectly turn those into shifts 0..15.
        if let NarrowConversion::Wrapping(Some(shift)) = narrow.conversion {
            let amount = match shift {
                WordShift::Masked(register) => register,
                WordShift::LowFiveBits(source) => {
                    let instruction = alloc_inst(next_inst_id);
                    let masked = push_vreg(function, gpr_class, u64_ty, instruction, 1)?;
                    vec_preheader.instructions.push(build_inst(
                        instruction,
                        SelectedInstructionKind::BitwiseAndI64Mask { width: 5 },
                        constraints.keys.extend_integer_word,
                        &[source, masked],
                        catalog,
                        op_prov.clone(),
                    )?);
                    masked
                }
            };
            // PSLLW consumes one unsigned low quadword count. Broadcasting
            // would make even a shift by one exceed the lane width.
            let (count_kind, count_key, shift_kind, shift_key) = if memory.x86 {
                (
                    Kind::PackedFromGpr64ZeroExtend,
                    keys.packed_from_gpr64_zero_extend,
                    Kind::PackedShiftLeftUniformI16x8Reg,
                    keys.packed_binary_128_tied_left_reg,
                )
            } else {
                (
                    Kind::PackedBroadcastGpr {
                        lane_bytes: 2,
                        half_width: false,
                    },
                    keys.packed_broadcast_gpr,
                    Kind::PackedShiftLanesI16x8Reg,
                    keys.packed_shift_lanes_i16x8_reg,
                )
            };
            let count = packed(
                function,
                &mut vec_preheader.instructions,
                count_kind,
                count_key,
                &[amount],
                next_inst_id,
            )?;
            stored = packed(
                function,
                &mut body_insts,
                shift_kind,
                shift_key,
                &[stored, count],
                next_inst_id,
            )?;
        }
    }
    if let LoopOutput::Store {
        base,
        place,
        instruction,
    } = lp.output
    {
        emit_access(
            function,
            &mut body_insts,
            base,
            place,
            instruction,
            store_bytes,
            Some(stored),
            next_inst_id,
        )?;
    }

    let counter = if group_index || advance_bytes {
        initial_offset
    } else {
        lp.iv
    };
    let tail_update = body_insts.len();
    let iv_add_id = alloc_inst(next_inst_id);
    let iv_next_vreg = push_vreg(function, gpr_class, u64_ty, iv_add_id, 2)?;
    let iv_add_inst = build_inst(
        iv_add_id,
        SelectedInstructionKind::WrappingAddI64,
        constraints.keys.add_i64,
        &[counter, step_register, iv_next_vreg],
        catalog,
        op_prov.clone(),
    )?;
    body_insts.push(iv_add_inst);

    let iv_copy_id = alloc_inst(next_inst_id);
    let iv_copy_inst = build_inst(
        iv_copy_id,
        SelectedInstructionKind::CopyI64,
        constraints.keys.copy_i64,
        &[iv_next_vreg, counter],
        catalog,
        op_prov.clone(),
    )?;
    body_insts.push(iv_copy_inst);

    // A constant smaller than two full vectors has no vector backedge.
    let terminator = if single_vector {
        SelectedTerminator::Jump {
            instruction: build_inst(
                alloc_inst(next_inst_id),
                SelectedInstructionKind::Jump,
                constraints.keys.jump,
                &[],
                catalog,
                op_prov.clone(),
            )?,
            successor: op_cont_edge(vector_exit),
        }
    } else {
        // A loop backedge must be the taken edge. Layout cannot put the
        // vector body immediately after itself as a fallthrough block.
        let branch = |kind, next_id: &mut u32| {
            build_inst(
                alloc_inst(next_id),
                kind,
                constraints.keys.conditional_branch,
                &[],
                catalog,
                op_prov.clone(),
            )
        };
        if let LoopLimit::Register(limit) = lp.limit
            && !advance_bytes
            && !memory.x86
            && !group_index
        {
            compare_remaining(function, &mut body_insts, limit, next_inst_id)?;
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: branch(
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    next_inst_id,
                )?,
                when_not_less: op_cont_edge(vec_body_id),
                when_less: op_cont_edge(scalar_header_id),
            }
        } else {
            body_insts.push(compare_index(
                alloc_inst(next_inst_id),
                counter,
                backedge_cutoff,
            )?);
            SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch(
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    next_inst_id,
                )?,
                when_less: op_cont_edge(vec_body_id),
                when_not_less: op_cont_edge(vector_exit),
            }
        }
    };
    function.blocks.push(vec_preheader);
    function.blocks.push(SelectedBlock {
        id: vec_body_id,
        origin: op_origin,
        instructions: body_insts,
        terminator,
    });
    if scaled_counter || group_index || byte_sum {
        // Recover the first unprocessed element only on the vector exit.
        // Skip edges still carry the original index, even for huge starts.
        let mut recovery = Vec::new();
        if group_index {
            recovery.push(build_inst(
                alloc_inst(next_inst_id),
                SelectedInstructionKind::AddShiftedLeftI64 { shift: group_shift },
                constraints.keys.add_i64,
                &[lp.iv, counter, lp.iv],
                catalog,
                op_prov.clone(),
            )?);
        } else if shift != 0 {
            recovery.push(build_inst(
                alloc_inst(next_inst_id),
                SelectedInstructionKind::ShiftRightU64Immediate { shift },
                constraints.keys.extend_integer_word,
                &[counter, lp.iv],
                catalog,
                op_prov.clone(),
            )?);
        }
        function.blocks.push(SelectedBlock {
            id: vector_exit,
            origin: op_origin,
            instructions: recovery,
            terminator: SelectedTerminator::Jump {
                instruction: build_inst(
                    alloc_inst(next_inst_id),
                    SelectedInstructionKind::Jump,
                    constraints.keys.jump,
                    &[],
                    catalog,
                    op_prov.clone(),
                )?,
                successor: op_cont_edge(if batch {
                    lp.header_block
                } else {
                    scalar_header_id
                }),
            },
        });
    }
    // The group guard and the single-vector cleanup must use the same units.
    if advance_bytes || (memory.x86 && lp.narrow.is_none() && !single_vector) {
        unroll::GroupLoop {
            memory,
            candidate: lp,
            bases: &base_ptr_map,
            dag_vregs: &dag_vregs,
            last_use: &last_use,
            place_index,
            counter,
            cutoff: backedge_cutoff,
            preheader: vec_preheader_id,
            tail: vec_body_id,
            tail_update,
            exit: vector_exit,
        }
        .prepend(function, constraints, catalog, next_inst_id, op_prov)?;
    }

    Ok(())
}

fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    vregs: &[VirtualRegisterId],
    catalog: &PreparedRegisterConstraintCatalog,
    provenance: SelectedInstructionProvenance,
) -> Result<SelectedInstruction, VectorizationError> {
    let constraint_row = row(catalog, key)?;
    if constraint_row.operands.len() != vregs.len() {
        return Err(VectorizationError::MalformedLoop);
    }
    let operands = constraint_row
        .operands
        .iter()
        .zip(vregs.iter())
        .map(|(spec, &virtual_register)| SelectedOperand {
            operand: spec.operand,
            virtual_register,
            access: spec.access,
            class: spec.class,
            fixed_view: spec.fixed_view,
            early_clobber: spec.early_clobber,
            tied_to: spec.tied_to,
        })
        .collect();
    Ok(SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands,
        implicit_uses: constraint_row.implicit_uses.clone(),
        implicit_defs: constraint_row.implicit_defs.clone(),
        clobbers: constraint_row.clobbers.clone(),
        provenance,
    })
}

#[cfg(test)]
mod tests {
    mod saturating_stores;

    use super::*;
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        IeeeFloatArithmeticForm, SelectedFunctionContracts, SelectedInvariantScratch,
        SelectedValueBinding, SelectedValueTransport,
        verify_selected_function_invariants_with_scratch,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, StructuralTypeId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{StructuralMultiplicity, StructuralParameterDeclaration};

    #[derive(Clone, Copy)]
    pub(super) enum TestLoopKind {
        U8Add,
        I16Add,
        I32Mul,
        I32Copy,
        TruncatedCopy,
        F32Add,
        AliasingDstSrc,
        RecurrenceSubOne,
        NonUnitStride,
        CallInsideBody,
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
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            },
            target: TargetStructuralParameter {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: Vec::new(),
                shape,
                placement: calling_conventions::ValuePlacement {
                    shape,
                    locations: Vec::new(),
                },
            },
        }
    }

    pub(super) fn build_loop_fixture(
        target: NativeTarget,
        kind: TestLoopKind,
    ) -> (
        SelectedFunction,
        LegalizedStructuralContract,
        SelectedSelectionConstraints,
        PreparedRegisterConstraintCatalog,
    ) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let constraints = SelectedSelectionConstraints {
            keys: keys.clone(),
            fixed_inputs: Vec::new(),
        };
        let catalog = env.constraints().clone();
        let gpr_class = row(&catalog, keys.add_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let op1 = OperationId::new(1).unwrap();
        let op_prov = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![op1],
            edges: Vec::new(),
            work: Vec::new(),
            obligations: Vec::new(),
            values: Vec::new(),
        });

        let place_dst = PlaceId::new(1).unwrap();
        let place_a = if matches!(
            kind,
            TestLoopKind::AliasingDstSrc | TestLoopKind::RecurrenceSubOne
        ) {
            place_dst
        } else {
            PlaceId::new(2).unwrap()
        };
        let place_b = PlaceId::new(3).unwrap();

        // Virtual registers:
        // v0 = dst_ptr (param 1), v1 = a_ptr (param 2), v2 = b_ptr (param 3)
        // v3 = limit (n), v4 = iv (block param at header block 0)
        // v5.. = body temporaries
        let mut vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_dst,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_a,
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_b,
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 3,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(0),
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mut next_id = 1u32;
        let mut alloc = || {
            let id = SelectedInstructionId(next_id);
            next_id += 1;
            id
        };
        let push_gpr = |vregs: &mut Vec<VirtualRegister>, inst: SelectedInstructionId, op: u16| {
            let id = VirtualRegisterId(vregs.len() as u32);
            vregs.push(VirtualRegister {
                id,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: inst,
                    operand: op,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            id
        };

        let blk_hdr = BlockId::new(1).unwrap();
        let blk_body = BlockId::new(2).unwrap();
        let blk_exit = BlockId::new(3).unwrap();
        let edge_enter = EdgeId::new(1).unwrap();
        let edge_exit = EdgeId::new(2).unwrap();
        let edge_back = EdgeId::new(3).unwrap();
        let edge_ret = EdgeId::new(4).unwrap();

        // Header block (SelectedBlockId(0)): cmp iv, limit; br_u64_lt body, exit
        let cmp_id = alloc();
        let cmp_inst = build_inst(
            cmp_id,
            SelectedInstructionKind::CompareI64,
            keys.compare_i64,
            &[VirtualRegisterId(4), VirtualRegisterId(3)],
            &catalog,
            op_prov.clone(),
        )
        .unwrap();
        let br_id = alloc();
        let br_inst = build_inst(
            br_id,
            SelectedInstructionKind::ConditionalBranchU64LessThan,
            keys.conditional_branch,
            &[],
            &catalog,
            op_prov.clone(),
        )
        .unwrap();
        let header_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(blk_hdr),
            instructions: vec![cmp_inst],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: br_inst,
                when_less: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    source_target: blk_body,
                    psi_edge: Some(edge_enter),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    source_target: blk_exit,
                    psi_edge: Some(edge_exit),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };

        // Body block (SelectedBlockId(1))
        let mut body_insts = Vec::new();
        let mut memory_accesses = Vec::new();
        let iv = VirtualRegisterId(4);
        let dst_ptr = VirtualRegisterId(0);
        let a_ptr = if matches!(
            kind,
            TestLoopKind::AliasingDstSrc | TestLoopKind::RecurrenceSubOne
        ) {
            VirtualRegisterId(0)
        } else {
            VirtualRegisterId(1)
        };
        let b_ptr = VirtualRegisterId(2);

        let (elem_size, load_kind, op_kind, op_key, step) = match kind {
            TestLoopKind::U8Add | TestLoopKind::AliasingDstSrc | TestLoopKind::CallInsideBody => (
                1u8,
                SelectedInstructionKind::Load8 { byte_offset: 0 },
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                1i32,
            ),
            TestLoopKind::RecurrenceSubOne => (
                1u8,
                SelectedInstructionKind::Load8 { byte_offset: 0 },
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                1i32,
            ),
            TestLoopKind::NonUnitStride => (
                1u8,
                SelectedInstructionKind::Load8 { byte_offset: 0 },
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                2i32,
            ),
            TestLoopKind::I16Add => (
                2u8,
                SelectedInstructionKind::Load16 { byte_offset: 0 },
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                1i32,
            ),
            TestLoopKind::I32Mul | TestLoopKind::I32Copy | TestLoopKind::TruncatedCopy => (
                4u8,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                SelectedInstructionKind::WrappingMultiplyI64,
                keys.multiply_i64,
                1i32,
            ),
            TestLoopKind::F32Add => (
                4u8,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                SelectedInstructionKind::NearestIeeeFloatArithmetic {
                    form: IeeeFloatArithmeticForm {
                        operation: IeeeFloatArithmeticOperation::Add,
                        format: IeeeFloatFormat::Binary32,
                    },
                },
                keys.ieee_float_arithmetic.unwrap(),
                1i32,
            ),
        };
        let load_key = match elem_size {
            1 => keys.load8.unwrap(),
            2 => keys.load16.unwrap(),
            4 => keys.load32.unwrap(),
            _ => unreachable!(),
        };
        let shift = match elem_size {
            1 => 0u8,
            2 => 1u8,
            4 => 2u8,
            _ => unreachable!(),
        };

        let idx_for_a = if matches!(kind, TestLoopKind::RecurrenceSubOne) {
            let sub_id = alloc();
            let v_sub = push_gpr(&mut vregs, sub_id, 1);
            body_insts.push(
                build_inst(
                    sub_id,
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    keys.subtract_i64_immediate,
                    &[iv, v_sub],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            v_sub
        } else {
            iv
        };

        let byte_off_a = if shift == 0 {
            idx_for_a
        } else {
            let s_id = alloc();
            let v_s = push_gpr(&mut vregs, s_id, 1);
            body_insts.push(
                build_inst(
                    s_id,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                    keys.extend_integer_word,
                    &[idx_for_a, v_s],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            v_s
        };

        let addr_a_id = alloc();
        let addr_a = push_gpr(&mut vregs, addr_a_id, 2);
        body_insts.push(
            build_inst(
                addr_a_id,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                &[a_ptr, byte_off_a, addr_a],
                &catalog,
                op_prov.clone(),
            )
            .unwrap(),
        );
        let ld_a_id = alloc();
        let val_a = push_gpr(&mut vregs, ld_a_id, 1);
        body_insts.push(
            build_inst(
                ld_a_id,
                load_kind,
                load_key,
                &[addr_a, val_a],
                &catalog,
                op_prov.clone(),
            )
            .unwrap(),
        );
        memory_accesses.push(SelectedMemoryAccess {
            instruction: ld_a_id,
            origin: SelectedMemoryAccessOrigin::Operation(op1),
            place: place_a,
            byte_offset: 0,
            byte_count: u32::from(elem_size),
            role: SelectedMemoryAccessRole::ReadPlace,
        });

        let val_res = if matches!(kind, TestLoopKind::I32Copy) {
            val_a
        } else if matches!(kind, TestLoopKind::TruncatedCopy) {
            let extension = alloc();
            let truncated = push_gpr(&mut vregs, extension, 1);
            body_insts.push(
                build_inst(
                    extension,
                    SelectedInstructionKind::ZeroExtendU8,
                    keys.extend_integer_word,
                    &[val_a, truncated],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            truncated
        } else {
            let addr_b_id = alloc();
            let addr_b = push_gpr(&mut vregs, addr_b_id, 2);
            body_insts.push(
                build_inst(
                    addr_b_id,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    &[b_ptr, byte_off_a, addr_b],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            let ld_b_id = alloc();
            let val_b = push_gpr(&mut vregs, ld_b_id, 1);
            body_insts.push(
                build_inst(
                    ld_b_id,
                    load_kind,
                    load_key,
                    &[addr_b, val_b],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            memory_accesses.push(SelectedMemoryAccess {
                instruction: ld_b_id,
                origin: SelectedMemoryAccessOrigin::Operation(op1),
                place: place_b,
                byte_offset: 0,
                byte_count: u32::from(elem_size),
                role: SelectedMemoryAccessRole::ReadPlace,
            });

            if matches!(kind, TestLoopKind::CallInsideBody) {
                let call_id = alloc();
                body_insts.push(
                    build_inst(
                        call_id,
                        SelectedInstructionKind::CallUnit {
                            target: selected_instructions::SelectedCallTarget::Machine(
                                MachineId::new(99).unwrap(),
                            ),
                        },
                        keys.call_unit[0],
                        &[],
                        &catalog,
                        op_prov.clone(),
                    )
                    .unwrap(),
                );
            }

            let op_id = alloc();
            let val_res = push_gpr(&mut vregs, op_id, 2);
            body_insts.push(
                build_inst(
                    op_id,
                    op_kind,
                    op_key,
                    &[val_a, val_b, val_res],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );

            val_res
        };

        let byte_off_dst = if shift == 0 {
            iv
        } else {
            let s_id = alloc();
            let v_s = push_gpr(&mut vregs, s_id, 1);
            body_insts.push(
                build_inst(
                    s_id,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                    keys.extend_integer_word,
                    &[iv, v_s],
                    &catalog,
                    op_prov.clone(),
                )
                .unwrap(),
            );
            v_s
        };
        let addr_dst_id = alloc();
        let addr_dst = push_gpr(&mut vregs, addr_dst_id, 2);
        body_insts.push(
            build_inst(
                addr_dst_id,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                &[dst_ptr, byte_off_dst, addr_dst],
                &catalog,
                op_prov.clone(),
            )
            .unwrap(),
        );
        let st_id = alloc();
        body_insts.push(
            build_inst(
                st_id,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: elem_size,
                },
                keys.store.unwrap(),
                &[addr_dst, val_res],
                &catalog,
                op_prov.clone(),
            )
            .unwrap(),
        );
        memory_accesses.push(SelectedMemoryAccess {
            instruction: st_id,
            origin: SelectedMemoryAccessOrigin::Operation(op1),
            place: place_dst,
            byte_offset: 0,
            byte_count: u32::from(elem_size),
            role: SelectedMemoryAccessRole::WritePlace,
        });

        let inc_id = alloc();
        let iv_next = push_gpr(&mut vregs, inc_id, 1);
        body_insts.push(
            build_inst(
                inc_id,
                SelectedInstructionKind::WrappingAddI64Immediate { offset: step },
                keys.add_i64_immediate,
                &[iv, iv_next],
                &catalog,
                op_prov.clone(),
            )
            .unwrap(),
        );
        let jmp_id = alloc();
        let jmp_inst = build_inst(
            jmp_id,
            SelectedInstructionKind::Jump,
            keys.jump,
            &[],
            &catalog,
            op_prov.clone(),
        )
        .unwrap();
        let body_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(blk_body),
            instructions: body_insts,
            terminator: SelectedTerminator::Jump {
                instruction: jmp_inst,
                successor: SelectedSuccessor {
                    block: SelectedBlockId(0),
                    source_target: blk_hdr,
                    psi_edge: Some(edge_back),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: vec![SelectedValueBinding {
                        semantic: ValueBinding {
                            parameter: ValueId::new(2).unwrap(),
                            argument: ValueId::new(3).unwrap(),
                            scalar_type: u64_ty,
                        },
                        transport: SelectedValueTransport::Registers {
                            parameter: iv,
                            argument: iv_next,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };

        let ret_id = alloc();
        let ret_inst = build_inst(
            ret_id,
            SelectedInstructionKind::ReturnUnit,
            keys.return_unit,
            &[],
            &catalog,
            op_prov,
        )
        .unwrap();
        let exit_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(blk_exit),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: edge_ret,
            },
        };

        let structural = LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: vec![
                make_structural_param(1, 0, StructuralAccess::MutableBorrow, 1),
                make_structural_param(2, 1, StructuralAccess::SharedBorrow, 2),
                make_structural_param(3, 2, StructuralAccess::SharedBorrow, 2),
            ],
            structural_places: Vec::new(),
            entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        };

        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: Some(structural.clone()),
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses,
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![header_block, body_block, exit_block].into(),
        };

        (func, structural, constraints, catalog)
    }

    fn has_instruction(
        func: &SelectedFunction,
        pred: impl Fn(SelectedInstructionKind) -> bool,
    ) -> bool {
        func.instructions().any(|inst| pred(inst.kind))
    }

    #[test]
    fn vectorizes_positive_twins_on_macos_arm64_and_linux_x86_64() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (kind, expected_op) in [
                (
                    TestLoopKind::U8Add,
                    SelectedInstructionKind::PackedAddU8x16Reg,
                ),
                (
                    TestLoopKind::I16Add,
                    SelectedInstructionKind::PackedAddI16x8Reg,
                ),
                (
                    TestLoopKind::I32Mul,
                    SelectedInstructionKind::PackedMulI32x4Reg,
                ),
                (
                    TestLoopKind::F32Add,
                    SelectedInstructionKind::PackedAddF32x4Reg,
                ),
            ] {
                let (mut func, structural, constraints, catalog) = build_loop_fixture(target, kind);
                vectorize_scalar_loops_with_policy(
                    &mut func,
                    Some(&structural),
                    true,
                    true,
                    target == NativeTarget::macos_arm64(),
                    &constraints,
                    &catalog,
                )
                .unwrap();
                assert!(
                    func.ids_are_positions(),
                    "IDs must stay dense positions after vectorization"
                );
                let mut scratch = SelectedInvariantScratch::new();
                verify_selected_function_invariants_with_scratch(&func, &mut scratch)
                    .expect("vectorized function must satisfy all selected-function invariants");
                let (scale, operation) = if target == NativeTarget::linux_x64() {
                    use SelectedInstructionKind::PackedSseBinary128Reg;
                    use selected_instructions::instructions::SseIntegerOp;
                    match kind {
                        TestLoopKind::U8Add => (
                            1,
                            PackedSseBinary128Reg {
                                operation: SseIntegerOp::AddBytes,
                            },
                        ),
                        TestLoopKind::I16Add => (
                            2,
                            PackedSseBinary128Reg {
                                operation: SseIntegerOp::AddWords,
                            },
                        ),
                        TestLoopKind::I32Mul => (
                            4,
                            PackedSseBinary128Reg {
                                operation: SseIntegerOp::MulLowDoublewords,
                            },
                        ),
                        TestLoopKind::F32Add => (4, expected_op),
                        _ => unreachable!(),
                    }
                } else {
                    (1, expected_op)
                };
                for expected in [
                    SelectedInstructionKind::PackedLoad128Indexed {
                        byte_offset: 0,
                        scale,
                    },
                    operation,
                    SelectedInstructionKind::PackedStore128Indexed {
                        byte_offset: 0,
                        scale,
                    },
                ] {
                    assert!(
                        has_instruction(&func, |kind| kind == expected),
                        "expected {expected:?} on {target:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn rejects_negative_twins_on_macos_arm64_and_linux_x86_64() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for kind in [
                TestLoopKind::AliasingDstSrc,
                TestLoopKind::RecurrenceSubOne,
                TestLoopKind::NonUnitStride,
                TestLoopKind::CallInsideBody,
            ] {
                let (mut func, structural, constraints, catalog) = build_loop_fixture(target, kind);
                let before = func.clone();
                vectorize_scalar_loops_with_policy(
                    &mut func,
                    Some(&structural),
                    true,
                    true,
                    target == NativeTarget::macos_arm64(),
                    &constraints,
                    &catalog,
                )
                .unwrap();
                assert_eq!(
                    func, before,
                    "negative twin must remain untouched on {target:?}"
                );
                assert!(!has_instruction(&func, |k| {
                    matches!(
                        k,
                        SelectedInstructionKind::PackedLoad128 { .. }
                            | SelectedInstructionKind::PackedStore128 { .. }
                    )
                }));
            }

            // Policy negative twin: opportunistic vector registers disabled (e.g. UefiX64).
            let (mut func, structural, constraints, catalog) =
                build_loop_fixture(target, TestLoopKind::U8Add);
            let before = func.clone();
            vectorize_scalar_loops_with_policy(
                &mut func,
                Some(&structural),
                false,
                false,
                false,
                &constraints,
                &catalog,
            )
            .unwrap();
            assert_eq!(
                func, before,
                "disabled vector-register policy must leave scalar loop untouched"
            );

            // Exclusive-parameter precheck: a shared-only structural contract exits early.
            let (mut func, mut shared_only, constraints, catalog) =
                build_loop_fixture(target, TestLoopKind::U8Add);
            for parameter in &mut shared_only.parameters {
                parameter.semantic.access = StructuralAccess::SharedBorrow;
            }
            assert!(!has_exclusive_structural_parameter(Some(&shared_only)));
            let before = func.clone();
            vectorize_scalar_loops_with_policy(
                &mut func,
                Some(&shared_only),
                true,
                true,
                false,
                &constraints,
                &catalog,
            )
            .unwrap();
            assert_eq!(
                func, before,
                "shared-only structural contract must exit early without transforming"
            );
        }
    }

    pub(super) fn stored_operation(function: &mut SelectedFunction) -> &mut SelectedInstruction {
        let body = &mut function.blocks[1].instructions;
        let store = body
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
            .unwrap();
        let result = store.operands[1].virtual_register;
        body.iter_mut()
            .find(|inst| inst.vreg_defs().any(|id| id == result))
            .unwrap()
    }

    // Substitute the live-in scalar bound for an array operand. The index
    // still comes from the loop's backedge and the scalar tail is unchanged.
    pub(super) fn set_uniform_operand(
        function: &mut SelectedFunction,
        side: usize,
        source: VirtualRegisterId,
    ) -> &mut SelectedInstruction {
        let instruction = stored_operation(function);
        instruction.operands[side].virtual_register = source;
        let operation = instruction.provenance.operations[0];
        instruction
            .provenance
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(operation),
                units: 1,
            });
        instruction
    }

    #[test]
    fn broadcast_is_guarded_and_preserves_operand_order_and_tail() {
        for (kind, lane_bytes, operation) in [
            (
                TestLoopKind::U8Add,
                1,
                SelectedInstructionKind::PackedAddU8x16Reg,
            ),
            (
                TestLoopKind::I16Add,
                2,
                SelectedInstructionKind::PackedAddI16x8Reg,
            ),
            (
                TestLoopKind::I32Mul,
                4,
                SelectedInstructionKind::PackedMulI32x4Reg,
            ),
            (
                TestLoopKind::F32Add,
                4,
                SelectedInstructionKind::PackedAddF32x4Reg,
            ),
        ] {
            for side in [0, 1] {
                let (mut function, structural, constraints, catalog) =
                    build_loop_fixture(NativeTarget::macos_arm64(), kind);
                let coefficient = VirtualRegisterId(3);
                set_uniform_operand(&mut function, side, coefficient);
                let scalar = function.blocks[1].clone();
                vectorize_scalar_loops_with_policy(
                    &mut function,
                    Some(&structural),
                    true,
                    false,
                    true,
                    &constraints,
                    &catalog,
                )
                .unwrap();
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                assert_eq!(function.blocks[1], scalar);
                assert_eq!(
                    function
                        .instructions()
                        .map(|inst| inst.provenance.work.len())
                        .sum::<usize>(),
                    1
                );
                let mut splats = function.instructions().filter(|inst| {
                    matches!(
                        inst.kind,
                        SelectedInstructionKind::PackedBroadcastGpr { .. }
                    )
                });
                let splat = splats.next().expect("a uniform scalar should be broadcast");
                assert!(splats.next().is_none());
                assert_eq!(
                    splat.kind,
                    SelectedInstructionKind::PackedBroadcastGpr {
                        lane_bytes,
                        half_width: false,
                    }
                );
                assert_eq!(splat.operands[0].virtual_register, coefficient);
                let preheader = function
                    .blocks
                    .iter()
                    .find(|block| block.instructions.iter().any(|inst| inst.id == splat.id))
                    .unwrap();
                let SelectedTerminator::Jump { successor, .. } = &preheader.terminator else {
                    panic!("the broadcast must precede the vector loop")
                };
                // A group guard can now separate the broadcast from both
                // bodies. Every copy and the cleanup must use that one splat.
                let entry = function.block(successor.block).unwrap();
                let check_body = |body: &SelectedBlock| {
                    let mut operations = body
                        .instructions
                        .iter()
                        .filter(|inst| inst.kind == operation)
                        .peekable();
                    assert!(operations.peek().is_some());
                    for binary in operations {
                        assert_eq!(
                            binary.operands[side].virtual_register,
                            splat.operands[1].virtual_register
                        );
                    }
                };
                if let SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } = &entry.terminator
                    && when_less.block != entry.id
                {
                    check_body(function.block(when_less.block).unwrap());
                    check_body(function.block(when_not_less.block).unwrap());
                } else {
                    check_body(entry);
                }
            }
        }
    }

    #[test]
    fn avx_keeps_single_vector_float_maps_and_scalar_coefficients() {
        for broadcast in [false, true] {
            let (mut function, structural, constraints, catalog) =
                build_loop_fixture(NativeTarget::linux_x64(), TestLoopKind::F32Add);
            if broadcast {
                set_uniform_operand(&mut function, 1, VirtualRegisterId(3));
            }
            let original = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                false,
                false,
                &constraints,
                &catalog,
            )
            .unwrap();
            if broadcast {
                assert_eq!(function, original);
            } else {
                assert_eq!(
                    function
                        .instructions()
                        .filter(|instruction| instruction.kind
                            == SelectedInstructionKind::PackedAddF32x4Reg)
                        .count(),
                    1
                );
            }
        }
    }

    #[test]
    fn neon_broadcasts_a_live_float_once_and_requires_the_bit_transfer() {
        use IeeeFloatArithmeticOperation as Arithmetic;
        use SelectedInstructionKind as Kind;
        for (operation, packed) in [
            (Arithmetic::Add, Kind::PackedAddF32x4Reg),
            (Arithmetic::Subtract, Kind::PackedSubF32x4Reg),
            (Arithmetic::Multiply, Kind::PackedMulF32x4Reg),
        ] {
            for (neon, transfer) in [(true, true), (false, true), (true, false)] {
                let (mut function, structural, mut constraints, catalog) =
                    build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::F32Add);
                let format = IeeeFloatFormat::Binary32;
                let bridge_key = constraints.keys.float32_to_bits.unwrap();
                let bridge_row = row(&catalog, bridge_key).unwrap();
                let mut coefficient = function.virtual_registers[3].clone();
                let source = VirtualRegisterId(function.virtual_registers.len() as u32);
                coefficient.id = source;
                coefficient.class = bridge_row.operands[0].class;
                coefficient.scalar_type = ScalarType::IeeeFloat(format);
                coefficient.origin = VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(99).unwrap(),
                    parameter_index: 4,
                };
                function.virtual_registers.push(coefficient);
                let bridge_id = SelectedInstructionId(100);
                let bits = push_vreg(
                    &mut function,
                    bridge_row.operands[1].class,
                    ScalarType::IeeeFloat(format),
                    bridge_id,
                    1,
                )
                .unwrap();
                let bridge = build_inst(
                    bridge_id,
                    Kind::Float32ToBits,
                    bridge_key,
                    &[source, bits],
                    &catalog,
                    function.blocks[1].instructions[0].provenance.clone(),
                )
                .unwrap();
                function.blocks[1].instructions.insert(0, bridge);
                let binary = set_uniform_operand(&mut function, 0, bits);
                binary.kind = Kind::NearestIeeeFloatArithmetic {
                    form: IeeeFloatArithmeticForm { operation, format },
                };
                if !transfer {
                    constraints.keys.float32_to_bits = None;
                }
                let original = function.clone();
                vectorize_scalar_loops_with_policy(
                    &mut function,
                    Some(&structural),
                    true,
                    false,
                    neon,
                    &constraints,
                    &catalog,
                )
                .unwrap();
                if !neon || !transfer {
                    assert_eq!(function, original);
                    continue;
                }
                assert_eq!(function.blocks[1], original.blocks[1]);
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                let mut copies = function
                    .instructions()
                    .filter(|inst| inst.kind == Kind::Float32ToBits && inst.id != bridge_id);
                let copy = copies.next().unwrap();
                assert!(copies.next().is_none());
                assert_eq!(copy.operands[0].virtual_register, source);
                let splat = function
                    .instructions()
                    .find(|inst| {
                        matches!(
                            inst.kind,
                            Kind::PackedBroadcastGpr {
                                lane_bytes: 4,
                                half_width: false
                            }
                        )
                    })
                    .unwrap();
                assert_eq!(
                    copy.operands[1].virtual_register,
                    splat.operands[0].virtual_register
                );
                let mut operations = 0;
                for binary in function.instructions().filter(|inst| inst.kind == packed) {
                    assert_eq!(
                        binary.operands[0].virtual_register,
                        splat.operands[1].virtual_register
                    );
                    operations += 1;
                }
                assert_eq!(operations, 5, "four independent vectors and one cleanup");
            }
        }
    }

    #[test]
    fn unavailable_broadcasts_and_changing_coefficients_keep_the_scalar_loop() {
        for (enabled, has_key, source, changes_on_entry) in [
            (false, true, 3, false),
            (true, false, 3, false),
            (true, true, 4, false), // loop index
            (true, true, 5, false), // locally scaled index
            (true, true, 3, true),
        ] {
            let (mut function, structural, mut constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
            if !has_key {
                constraints.keys.packed_broadcast_gpr = None;
            }
            let coefficient = VirtualRegisterId(source);
            set_uniform_operand(&mut function, 1, coefficient);
            if changes_on_entry {
                let SelectedTerminator::Jump { successor, .. } = &function.blocks[1].terminator
                else {
                    unreachable!()
                };
                let mut binding = successor.bindings[0].clone();
                binding.transport = SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(4),
                    parameter: coefficient,
                };
                let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
                    &mut function.blocks[0].terminator
                else {
                    unreachable!()
                };
                when_less.bindings.push(binding);
            }
            let original = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                enabled,
                &constraints,
                &catalog,
            )
            .unwrap();
            assert_eq!(function, original);
        }
    }

    #[test]
    fn broadcast_rejects_unclaimed_work_obligations_and_updated_indices() {
        use semantic_vocabulary::ObligationId;
        #[derive(Debug)]
        enum Hazard {
            UnclaimedWork,
            InlinedObligation,
            UpdatedIndex,
        }
        for hazard in [
            Hazard::UnclaimedWork,
            Hazard::InlinedObligation,
            Hazard::UpdatedIndex,
        ] {
            let (mut function, structural, constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
            let arithmetic = set_uniform_operand(&mut function, 1, VirtualRegisterId(3));
            match hazard {
                Hazard::UnclaimedWork => arithmetic.provenance.operations.clear(),
                Hazard::InlinedObligation => arithmetic.provenance.push_inlined_obligation(
                    MachineId::new(1).unwrap(),
                    ObligationId::new(1).unwrap(),
                ),
                Hazard::UpdatedIndex => {
                    let body = &mut function.blocks[1];
                    let mut increment = body.instructions.pop().unwrap();
                    increment.operands[1].virtual_register = VirtualRegisterId(4);
                    body.instructions.insert(0, increment);
                    let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
                        unreachable!()
                    };
                    successor.bindings.clear();
                }
            }
            let original = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                true,
                &constraints,
                &catalog,
            )
            .unwrap();
            assert_eq!(function, original, "{hazard:?}");
        }
    }

    #[test]
    fn forwarded_and_literal_coefficients_must_have_one_reaching_definition() {
        for literal in [false, true] {
            for overwritten in [false, true] {
                let (mut function, structural, constraints, catalog) =
                    build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
                let index = VirtualRegisterId(4);
                let factor = VirtualRegisterId(3);
                let temporary = VirtualRegisterId(function.virtual_registers.len() as u32);
                let instruction = SelectedInstructionId(
                    function
                        .instructions_and_terminators()
                        .map(|inst| inst.id.0)
                        .max()
                        .unwrap()
                        + 1,
                );
                let provenance = function.blocks[1].instructions[0].provenance.clone();
                let mut register = function.virtual_registers[factor.0 as usize].clone();
                register.id = temporary;
                register.origin = VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand: u16::from(!literal),
                };
                function.virtual_registers.push(register);
                let definition = if literal {
                    build_inst(
                        instruction,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Signed(-10923),
                        },
                        constraints.keys.materialize_i64,
                        &[temporary],
                        &catalog,
                        provenance.clone(),
                    )
                } else {
                    build_inst(
                        instruction,
                        SelectedInstructionKind::CopyI64,
                        constraints.keys.copy_i64,
                        &[factor, temporary],
                        &catalog,
                        provenance.clone(),
                    )
                }
                .unwrap();
                let body = &mut function.blocks[1].instructions;
                body.insert(0, definition);
                if overwritten {
                    body.insert(
                        1,
                        build_inst(
                            SelectedInstructionId(instruction.0 + 1),
                            SelectedInstructionKind::CopyI64,
                            constraints.keys.copy_i64,
                            &[index, temporary],
                            &catalog,
                            provenance,
                        )
                        .unwrap(),
                    );
                }
                set_uniform_operand(&mut function, 1, temporary);
                let original = function.clone();
                vectorize_scalar_loops_with_policy(
                    &mut function,
                    Some(&structural),
                    true,
                    true,
                    true,
                    &constraints,
                    &catalog,
                )
                .unwrap();
                if overwritten {
                    assert_eq!(function, original);
                } else {
                    verify_selected_function_invariants_with_scratch(
                        &function,
                        &mut SelectedInvariantScratch::new(),
                    )
                    .unwrap();
                    let splat = function
                        .instructions()
                        .find(|inst| {
                            matches!(
                                inst.kind,
                                SelectedInstructionKind::PackedBroadcastGpr {
                                    lane_bytes: 4,
                                    half_width: false
                                }
                            )
                        })
                        .expect("coefficient available on vector entry");
                    assert_ne!(splat.operands[0].virtual_register, temporary);
                }
            }
        }
    }

    pub(super) fn packed_body(function: &SelectedFunction) -> &SelectedBlock {
        function
            .blocks
            .iter()
            .find(|block| {
                block.instructions.iter().any(|instruction| {
                    matches!(
                        instruction.kind,
                        SelectedInstructionKind::PackedStore128 { .. }
                            | SelectedInstructionKind::PackedStore128Indexed { .. }
                    )
                })
            })
            .expect("vector loop with a packed store")
    }

    fn assert_byte_induction(function: &SelectedFunction, shift: u8) {
        let body = packed_body(function);
        let SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        } = &body.terminator
        else {
            panic!("the byte index must take the unsigned backedge")
        };
        assert_eq!(when_less.block, body.id);
        let offset = body.instructions.last().unwrap().operands[0].virtual_register;
        for instruction in &body.instructions {
            match instruction.kind {
                SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale }
                | SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } => {
                    assert_eq!((byte_offset, scale), (0, 1));
                    assert_eq!(instruction.operands[1].virtual_register, offset);
                }
                SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. } => {
                    panic!("every packed access must share the unscaled byte counter");
                }
                _ => {}
            }
        }
        let exit = function.block(when_not_less.block).unwrap();
        let [restore] = exit.instructions.as_slice() else {
            panic!("convert to elements exactly once on the vector exit")
        };
        assert_eq!(
            restore.kind,
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
        );
        assert!(restore.vreg_uses().eq([offset]));
        assert!(restore.vreg_defs().eq([VirtualRegisterId(4)]));
        let SelectedTerminator::Jump { successor, .. } = &exit.terminator else {
            panic!("expected scalar cleanup")
        };
        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_not_less, .. } =
            &function.blocks[0].terminator
        else {
            panic!("expected an element count guard")
        };
        assert_eq!(successor.block, when_not_less.block);
    }

    #[test]
    fn dynamic_byte_offsets_require_indexed_rows_and_a_representable_end() {
        for (kind, shift) in [
            (TestLoopKind::I16Add, 1),
            (TestLoopKind::I32Mul, 2),
            (TestLoopKind::F32Add, 2),
        ] {
            for (load, store) in [(true, true), (false, true), (true, false)] {
                let (mut function, structural, mut constraints, catalog) =
                    build_loop_fixture(NativeTarget::macos_arm64(), kind);
                if !load {
                    constraints.keys.packed_load32_indexed = None;
                }
                if !store {
                    constraints.keys.packed_store32_indexed = None;
                }
                let scalar_body = function.blocks[1].clone();
                vectorize_scalar_loops_with_policy(
                    &mut function,
                    Some(&structural),
                    true,
                    true,
                    true,
                    &constraints,
                    &catalog,
                )
                .unwrap();
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                assert_eq!(function.blocks[1], scalar_body);
                if load && store {
                    assert_byte_induction(&function, shift);
                    let overflow = IntegerValue::Unsigned(1u128 << (64 - shift));
                    let guard = function
                        .blocks
                        .iter()
                        .find(|block| {
                            block.instructions.iter().any(|instruction| {
                                instruction.kind
                                    == SelectedInstructionKind::MaterializeI64 { value: overflow }
                            })
                        })
                        .expect("the entire byte extent must be representable");
                    let [threshold, compare] = guard.instructions.as_slice() else {
                        panic!("expected an unsigned comparison with the overflow threshold")
                    };
                    assert_eq!(compare.kind, SelectedInstructionKind::CompareI64);
                    assert!(
                        compare
                            .vreg_uses()
                            .eq([VirtualRegisterId(3), threshold.operands[0].virtual_register])
                    );
                    let scalar_target = |block: &SelectedBlock| {
                        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            when_not_less,
                            ..
                        } = &block.terminator
                        else {
                            panic!("expected an unsigned skip edge")
                        };
                        when_not_less.block
                    };
                    assert_eq!(scalar_target(guard), scalar_target(&function.blocks[0]));
                } else {
                    assert!(
                        packed_body(&function)
                            .instructions
                            .iter()
                            .any(|instruction| instruction.kind
                                == SelectedInstructionKind::ShiftLeftI64Immediate { shift })
                    );
                }
            }
        }
    }

    fn check_constant_loop(
        kind: TestLoopKind,
        limit: u64,
        enabled: bool,
        expected: Option<SelectedInstructionKind>,
    ) {
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), kind);
        let limit_value = IntegerValue::Unsigned(u128::from(limit));
        if limit <= 4095 {
            let compare = &mut function.blocks[0].instructions[0];
            *compare = build_inst(
                compare.id,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: limit_value,
                },
                constraints.keys.compare_i64_immediate,
                &[compare.operands[0].virtual_register],
                &catalog,
                compare.provenance.clone(),
            )
            .unwrap();
        } else {
            let instruction = SelectedInstructionId(
                function
                    .instructions_and_terminators()
                    .map(|inst| inst.id.0)
                    .max()
                    .unwrap()
                    + 1,
            );
            let compare = &function.blocks[0].instructions[0];
            let setup = build_inst(
                instruction,
                SelectedInstructionKind::MaterializeI64 { value: limit_value },
                constraints.keys.materialize_i64,
                &[compare.operands[1].virtual_register],
                &catalog,
                compare.provenance.clone(),
            )
            .unwrap();
            function.blocks[0].instructions.insert(0, setup);
        }
        let before = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            enabled,
            enabled,
            true,
            &constraints,
            &catalog,
        )
        .unwrap();
        if let Some(expected) = expected {
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
            assert!(has_instruction(&function, |kind| kind == expected));
            let body = packed_body(&function);
            let shift = match kind {
                TestLoopKind::U8Add => 0,
                TestLoopKind::I16Add => 1,
                _ => 2,
            };
            let lanes = 16 >> shift;
            if limit < 2 * lanes {
                assert!(!has_instruction(&function, |kind| matches!(
                    kind,
                    SelectedInstructionKind::PackedLoad128Pair { .. }
                        | SelectedInstructionKind::PackedStore128Pair { .. }
                )));
            }
            if shift != 0 && limit >= 2 * lanes && limit <= u64::MAX >> shift {
                let cutoff = (limit - lanes + 1) << shift;
                let compare = body.instructions.last().unwrap();
                if cutoff <= 4095 {
                    assert_eq!(
                        compare.kind,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(u128::from(cutoff)),
                        }
                    );
                } else {
                    let bound = compare.operands[1].virtual_register;
                    assert!(function.instructions().any(|instruction| instruction.kind
                        == SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(cutoff))
                        }
                        && instruction.vreg_defs().eq([bound])));
                }
                assert_byte_induction(&function, shift);
            } else {
                assert!(!has_instruction(&function, |kind| matches!(
                    kind,
                    SelectedInstructionKind::ShiftRightU64Immediate { .. }
                )));
            }
            match &body.terminator {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } => {
                    assert_eq!(when_less.block, body.id);
                    assert_ne!(when_not_less.block, body.id);
                }
                SelectedTerminator::Jump { successor, .. } => assert_ne!(successor.block, body.id),
                _ => panic!("the vector loop must take its backedge and fall through to the tail"),
            }
        } else {
            assert_eq!(function, before);
        }
    }

    #[test]
    fn literal_bounds_require_at_least_one_complete_vector() {
        for (kind, lanes, expected) in [
            (
                TestLoopKind::U8Add,
                16,
                SelectedInstructionKind::PackedAddU8x16Reg,
            ),
            (
                TestLoopKind::I16Add,
                8,
                SelectedInstructionKind::PackedAddI16x8Reg,
            ),
            (
                TestLoopKind::I32Mul,
                4,
                SelectedInstructionKind::PackedMulI32x4Reg,
            ),
            (
                TestLoopKind::F32Add,
                4,
                SelectedInstructionKind::PackedAddF32x4Reg,
            ),
        ] {
            check_constant_loop(kind, lanes - 1, true, None);
            for limit in [
                lanes,
                lanes + 1,
                2 * lanes - 1,
                2 * lanes,
                256,
                4095,
                4096,
                8192,
                u64::MAX >> 2,
                (u64::MAX >> 2) + 1,
                u64::MAX >> 1,
                (u64::MAX >> 1) + 1,
                u64::MAX,
            ] {
                check_constant_loop(kind, limit, true, Some(expected));
            }
        }
    }

    #[test]
    fn fixed_identity_copies_respect_the_vector_copy_policy() {
        check_constant_loop(
            TestLoopKind::I32Copy,
            8,
            true,
            Some(SelectedInstructionKind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 1,
            }),
        );
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
        let before = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            false,
            false,
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(function, before);
    }

    fn conversion_targets() -> impl Iterator<Item = (NativeTarget, LoopIsa)> {
        use target::{TargetProfile, X86FeatureSet, X86TargetFeature};
        let profiles = [
            TargetProfile::LinuxX64,
            TargetProfile::MacosX64,
            TargetProfile::WindowsX64,
        ];
        std::iter::once((NativeTarget::macos_arm64(), LoopIsa::Neon)).chain(
            profiles.into_iter().flat_map(|profile| {
                [X86TargetFeature::Sse4_1, X86TargetFeature::Avx2].map(|feature| {
                    (
                        profile.native_target(),
                        LoopIsa::for_target(Some(profile), X86FeatureSet::from_feature(feature)),
                    )
                })
            }),
        )
    }

    #[test]
    fn narrowing_shares_one_index_and_requires_a_proved_shift_and_distinct_parameters() {
        for (target, isa) in conversion_targets() {
            check_narrowing(target, isa);
        }
    }

    fn check_narrowing(target: NativeTarget, isa: LoopIsa) {
        use SelectedInstructionKind as Kind;
        let (mut original, structural, constraints, catalog) =
            build_loop_fixture(target, TestLoopKind::TruncatedCopy);
        let keys = &constraints.keys;
        let destination = VirtualRegisterId(0);
        let source = VirtualRegisterId(1);
        let limit = VirtualRegisterId(3);
        let index = VirtualRegisterId(4);
        let count = VirtualRegisterId(5);
        let loaded = VirtualRegisterId(6);
        let shifted = VirtualRegisterId(7);
        let next = VirtualRegisterId(8);
        let provenance = original.blocks[0].instructions[0].provenance.clone();
        let make = |id, kind, key, operands: &[VirtualRegisterId]| {
            build_inst(
                SelectedInstructionId(id),
                kind,
                key,
                operands,
                &catalog,
                provenance.clone(),
            )
            .unwrap()
        };
        let mut entry = original.blocks[1].clone();
        entry.id = SelectedBlockId(3);
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &mut entry.terminator
        else {
            unreachable!()
        };
        successor.bindings.clear();
        instruction.id = SelectedInstructionId(100);
        entry.instructions = vec![make(
            101,
            Kind::BitwiseAndI64Mask { width: 5 },
            keys.extend_integer_word,
            &[limit, count],
        )];
        original.entry_block = entry.id;
        original.blocks.push(entry);
        original.virtual_registers.truncate(9);
        for (register, instruction, operand) in [
            (count, 101, 1),
            (loaded, 102, 2),
            (shifted, 103, 2),
            (next, 105, 1),
        ] {
            original.virtual_registers[register.0 as usize].origin =
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(instruction),
                    operand,
                };
        }
        let body = &mut original.blocks[1];
        body.instructions = vec![
            make(
                102,
                Kind::LoadIndexed {
                    byte_offset: 0,
                    byte_size: 4,
                    scale: 4,
                    signed: true,
                },
                keys.load_indexed.unwrap(),
                &[source, index, loaded],
            ),
            make(
                103,
                Kind::WrappingShiftLeftI64,
                keys.shift_i64,
                &[loaded, count, shifted],
            ),
            make(
                104,
                Kind::StoreIndexed {
                    byte_offset: 0,
                    byte_size: 2,
                    scale: 2,
                },
                keys.store_indexed.unwrap(),
                &[destination, index, shifted],
            ),
            make(
                105,
                Kind::WrappingAddI64Immediate { offset: 1 },
                keys.add_i64_immediate,
                &[index, next],
            ),
        ];
        let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
            unreachable!()
        };
        successor.bindings[0].transport = SelectedValueTransport::Registers {
            parameter: index,
            argument: next,
        };
        original.memory_accesses[0].instruction = SelectedInstructionId(102);
        original.memory_accesses[1].instruction = SelectedInstructionId(104);
        original.memory_accesses[1].byte_count = 2;
        // Deliberately stale inlined place numbers cannot prove alias freedom.
        original.memory_accesses[0].place = PlaceId::new(1).unwrap();
        original.memory_accesses[1].place = PlaceId::new(2).unwrap();

        let run = |function: &mut SelectedFunction, available: &SelectedSelectionConstraints| {
            vectorize_scalar_loops(
                function,
                Some(&structural),
                LoopPass::PromotedConversions { isa },
                target,
                available,
                &catalog,
            )
            .unwrap();
        };
        let mut packed = original.clone();
        run(&mut packed, &constraints);
        verify_selected_function_invariants_with_scratch(
            &packed,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        let x86 = matches!(isa, LoopIsa::X86(_));
        let wide = matches!(isa, LoopIsa::X86(features) if features.contains(target::X86TargetFeature::Avx2));
        let shift = if x86 {
            Kind::PackedShiftLeftUniformI16x8Reg
        } else {
            Kind::PackedShiftLanesI16x8Reg
        };
        let body = packed
            .blocks
            .iter()
            .find(|block| block.instructions.iter().any(|inst| inst.kind == shift))
            .unwrap();
        assert_eq!(packed.blocks[1], original.blocks[1]);
        let load = &body.instructions[0];
        let (shift_index, width) = if wide {
            assert_eq!(
                load.kind,
                Kind::PackedLoad256Indexed {
                    byte_offset: 0,
                    scale: 4
                }
            );
            assert_eq!(
                body.instructions[1].kind,
                Kind::PackedSllI32x8Reg { count: 16 }
            );
            assert_eq!(
                body.instructions[2].kind,
                Kind::PackedSraI32x8Reg { count: 16 }
            );
            assert_eq!(body.instructions[3].kind, Kind::PackedPackI32x8ToI16x16Reg);
            assert_eq!(body.instructions[4].kind, Kind::PackedExtractLow128Of256Reg);
            (5, 32)
        } else {
            assert_eq!(
                load.kind,
                Kind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: if x86 { 4 } else { 16 }
                }
            );
            assert_eq!(
                body.instructions[1].kind,
                Kind::PackedNarrowI32x4ToI16x4WrappingReg
            );
            (2, 16)
        };
        let shifted = &body.instructions[shift_index];
        assert_eq!(shifted.kind, shift);
        if x86 {
            let amount = shifted.operands[1].virtual_register;
            assert!(packed.instructions().any(|instruction| instruction.kind
                == Kind::PackedFromGpr64ZeroExtend
                && instruction.vreg_uses().eq([count])
                && instruction.vreg_defs().eq([amount])));
            assert_eq!(load.operands[1].virtual_register, index);
        }
        let store = &body.instructions[shift_index + 1];
        assert_eq!(
            store.kind,
            if wide {
                Kind::PackedStore128Indexed {
                    byte_offset: 0,
                    scale: 2,
                }
            } else {
                Kind::PackedStore64Indexed {
                    byte_offset: 0,
                    scale: if x86 { 2 } else { 8 },
                }
            }
        );
        assert_eq!(
            load.operands[1].virtual_register,
            store.operands[1].virtual_register
        );
        for (instruction, place, width) in [(load, 2, width), (store, 1, width / 2)] {
            let access = packed
                .memory_accesses
                .iter()
                .find(|access| access.instruction == instruction.id)
                .unwrap();
            assert_eq!(
                (access.place, access.byte_count),
                (PlaceId::new(place).unwrap(), width)
            );
        }
        let unchanged = |mut function: SelectedFunction,
                         available: &SelectedSelectionConstraints| {
            let before = function.clone();
            run(&mut function, available);
            assert_eq!(function, before);
        };
        let mut alias = original.clone();
        alias.blocks[1].instructions[0].operands[0].virtual_register = destination;
        unchanged(alias, &constraints);
        let mut stale = original.clone();
        // A second assignment outside the loop means the declared parameter
        // alone no longer justifies independent read and write addresses.
        stale.blocks[2].instructions.push(make(
            106,
            Kind::CopyI64,
            keys.copy_i64,
            &[destination, source],
        ));
        unchanged(stale, &constraints);
        let mut transferred = original.clone();
        let SelectedTerminator::Jump { successor, .. } = &mut transferred.blocks[1].terminator
        else {
            unreachable!()
        };
        let mut binding = successor.bindings[0].clone();
        binding.transport = SelectedValueTransport::Registers {
            parameter: source,
            argument: destination,
        };
        successor.bindings.push(binding);
        unchanged(transferred, &constraints);

        let mut body_mask = original.clone();
        let mask = body_mask.blocks[3].instructions.remove(0);
        body_mask.blocks[1].instructions.insert(1, mask);
        run(&mut body_mask, &constraints);
        assert!(has_instruction(&body_mask, |kind| kind == shift));
        if x86 {
            let count_move = body_mask
                .instructions()
                .find(|instruction| instruction.kind == Kind::PackedFromGpr64ZeroExtend)
                .unwrap();
            let masked = count_move.operands[0].virtual_register;
            assert!(body_mask.instructions().any(|instruction| instruction.kind
                == Kind::BitwiseAndI64Mask { width: 5 }
                && instruction.vreg_uses().eq([limit])
                && instruction.vreg_defs().eq([masked])));
        }
        for mask_in_body in [false, true] {
            let mut copy = original.clone();
            let register = &copy.virtual_registers[count.0 as usize];
            let (class, scalar_type) = (register.class, register.scalar_type);
            let pinned =
                push_vreg(&mut copy, class, scalar_type, SelectedInstructionId(106), 1).unwrap();
            copy.blocks[1].instructions[1].operands[1].virtual_register = pinned;
            copy.blocks[1]
                .instructions
                .insert(1, make(106, Kind::CopyI64, keys.copy_i64, &[count, pinned]));
            if mask_in_body {
                let mask = copy.blocks[3].instructions.remove(0);
                copy.blocks[1].instructions.insert(1, mask);
            }
            let mut wrong_mask = copy.clone();
            let mask = wrong_mask
                .blocks
                .iter_mut()
                .flat_map(|block| &mut block.instructions)
                .find(|instruction| instruction.id == SelectedInstructionId(101))
                .unwrap();
            mask.kind = Kind::BitwiseAndI64Mask { width: 4 };
            unchanged(wrong_mask, &constraints);
            run(&mut copy, &constraints);
            assert!(has_instruction(&copy, |kind| kind == shift));
        }
        let mut varying = original.clone();
        varying.blocks[1].instructions[1].operands[1].virtual_register = index;
        unchanged(varying, &constraints);
        let mut unmasked = original.clone();
        unmasked.blocks[1].instructions[1].operands[1].virtual_register = limit;
        unchanged(unmasked, &constraints);
        let mut unavailable = constraints.clone();
        unavailable.keys.packed_store64_indexed = None;
        unchanged(original.clone(), &unavailable);
        let mut unavailable = constraints.clone();
        unavailable.keys.packed_narrow_i32x4_to_i16x4_wrapping_reg = None;
        unchanged(original, &unavailable);
    }

    #[test]
    fn signed_field_maps_need_two_disjoint_bounded_ranges_and_packed_shifts() {
        for (target, isa) in conversion_targets() {
            check_signed_fields(target, isa);
        }
    }

    fn check_signed_fields(target: NativeTarget, isa: LoopIsa) {
        use SelectedInstructionKind as Kind;
        let (mut original, structural, constraints, catalog) =
            build_loop_fixture(target, TestLoopKind::TruncatedCopy);
        let projected = VirtualRegisterId(1);
        let root = VirtualRegisterId(0);
        let place = PlaceId::new(1).unwrap();
        let index = ValueId::new(2).unwrap();
        let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
        let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);
        let source_offset = 12;
        let end = 19;
        let adjacent = source_offset + 4 * end;

        // The simplifier puts the read field's projection before the loop
        // and keeps the write displacement on the scalar store.
        let mut entry = original.blocks[1].clone();
        entry.id = SelectedBlockId(3);
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &mut entry.terminator
        else {
            unreachable!()
        };
        successor.bindings.clear();
        instruction.id = SelectedInstructionId(101);
        let address = SelectedInstructionId(100);
        entry.instructions = vec![
            build_inst(
                address,
                Kind::AddressOffset {
                    byte_offset: source_offset,
                },
                constraints.keys.address_offset.unwrap(),
                &[root, projected],
                &catalog,
                instruction.provenance.clone(),
            )
            .unwrap(),
        ];
        original.virtual_registers[1].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: address,
            place,
            byte_offset: source_offset,
        };
        original.entry_block = entry.id;
        original.blocks.push(entry);
        let compare = &mut original.blocks[0].instructions[0];
        *compare = build_inst(
            compare.id,
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(u128::from(end)),
            },
            constraints.keys.compare_i64_immediate,
            &[VirtualRegisterId(4)],
            &catalog,
            compare.provenance.clone(),
        )
        .unwrap();
        original.blocks[0].origin = SelectedBlockOrigin::Operation {
            source: BlockId::new(1).unwrap(),
            operation: OperationId::new(1).unwrap(),
        };
        let read = &mut original.memory_accesses[0];
        read.byte_offset = source_offset;
        read.place = place;
        read.role = SelectedMemoryAccessRole::ReadIndexedPrimitive {
            index,
            stride: 4,
            extent: Some(u64::from(end)),
            obligation,
            accepted_fact,
        };
        if matches!(isa, LoopIsa::X86(_)) {
            // The x86 address fold absorbs the write-side shift and add
            // into the scalar SIB address before the conversion pass.
            let body = &mut original.blocks[1].instructions;
            let position = body
                .iter()
                .position(|instruction| matches!(instruction.kind, Kind::Store { .. }))
                .unwrap();
            let store = &body[position];
            let indexed = build_inst(
                store.id,
                Kind::StoreIndexed {
                    byte_offset: 0,
                    byte_size: 4,
                    scale: 4,
                },
                constraints.keys.store_indexed.unwrap(),
                &[
                    root,
                    VirtualRegisterId(4),
                    store.operands[1].virtual_register,
                ],
                &catalog,
                store.provenance.clone(),
            )
            .unwrap();
            body.splice(position - 2..=position, [indexed]);
        }
        for (conversion, displacement, capacity, shift_available, expected) in [
            (Kind::SignExtendI16, adjacent, end, true, Some(16)),
            (Kind::SignExtendI8, adjacent + 8, end, true, Some(24)),
            (Kind::SignExtendI16, adjacent - 1, end, true, None),
            (Kind::SignExtendI16, adjacent, end - 1, true, None),
            (Kind::SignExtendI16, adjacent, end, false, None),
            (Kind::ZeroExtendU8, adjacent, end, true, None),
        ] {
            let mut function = original.clone();
            let mut available = constraints.clone();
            if !shift_available {
                available.keys.packed_shift_right_i32x4_reg = None;
            }
            for instruction in &mut function.blocks[1].instructions {
                match &mut instruction.kind {
                    Kind::ZeroExtendU8 => instruction.kind = conversion,
                    Kind::Store { byte_offset, .. } => *byte_offset = displacement,
                    Kind::StoreIndexed { byte_offset, .. } => {
                        *byte_offset = displacement.try_into().unwrap()
                    }
                    _ => {}
                }
            }
            let write = &mut function.memory_accesses[1];
            write.byte_offset = displacement;
            write.role = SelectedMemoryAccessRole::WriteIndexedPrimitive {
                index,
                value: ValueId::new(3).unwrap(),
                stride: 4,
                extent: Some(u64::from(capacity)),
                obligation,
                accepted_fact,
            };
            let before = function.clone();
            vectorize_scalar_loops(
                &mut function,
                Some(&structural),
                LoopPass::PromotedConversions { isa },
                target,
                &available,
                &catalog,
            )
            .unwrap();
            if let Some(count) = expected {
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                assert_eq!(function.blocks[1], before.blocks[1]);
                let wide = matches!(isa, LoopIsa::X86(features) if features.contains(target::X86TargetFeature::Avx2));
                let body = if wide {
                    function
                        .blocks
                        .iter()
                        .find(|block| {
                            block.instructions.iter().any(|instruction| {
                                matches!(instruction.kind, Kind::PackedStore256Indexed { .. })
                            })
                        })
                        .unwrap()
                } else {
                    packed_body(&function)
                };
                let (left, right) = if wide {
                    (
                        Kind::PackedSllI32x8Reg { count },
                        Kind::PackedSraI32x8Reg { count },
                    )
                } else {
                    (
                        Kind::PackedShiftLeftU32x4Reg { count },
                        Kind::PackedShiftRightArithmeticI32x4Reg { count },
                    )
                };
                assert_eq!(body.instructions[1].kind, left);
                assert_eq!(body.instructions[2].kind, right);
                if isa == LoopIsa::Neon {
                    assert_byte_induction(&function, 2);
                } else {
                    assert!(matches!(
                        body.instructions[0].kind,
                        Kind::PackedLoad128Indexed {
                            scale: 4,
                            byte_offset: 0
                        } | Kind::PackedLoad256Indexed {
                            scale: 4,
                            byte_offset: 0
                        }
                    ));
                    let store = &body.instructions[3];
                    let byte_offset = displacement.try_into().unwrap();
                    assert_eq!(
                        store.kind,
                        if wide {
                            Kind::PackedStore256Indexed {
                                scale: 4,
                                byte_offset,
                            }
                        } else {
                            Kind::PackedStore128Indexed {
                                scale: 4,
                                byte_offset,
                            }
                        }
                    );
                    assert_eq!(store.operands[0].virtual_register, root);
                    assert_eq!(store.operands[1].virtual_register, VirtualRegisterId(4));
                }
                assert_eq!(
                    function
                        .memory_access(body.instructions[0].id)
                        .unwrap()
                        .byte_offset,
                    source_offset
                );
                assert_eq!(
                    function
                        .memory_access(body.instructions[3].id)
                        .unwrap()
                        .byte_offset,
                    displacement
                );
                assert!(has_instruction(&function, |kind| kind == conversion));
            } else {
                assert_eq!(function, before);
            }
        }
    }

    #[test]
    fn literal_bounds_keep_safety_and_target_checks() {
        for kind in [
            TestLoopKind::AliasingDstSrc,
            TestLoopKind::RecurrenceSubOne,
            TestLoopKind::NonUnitStride,
            TestLoopKind::CallInsideBody,
        ] {
            check_constant_loop(kind, 32, true, None);
        }
        check_constant_loop(TestLoopKind::U8Add, 32, false, None);
        check_constant_loop(TestLoopKind::TruncatedCopy, 32, true, None);
    }

    #[test]
    fn small_map_rehashes_and_overwrites_past_inline_limit() {
        let mut map: SmallMap<u64, u64> = SmallMap::new();
        for step in (1u64..=36).rev() {
            map.insert(step * 13, step);
            map.insert(step * 13, step + 100);
        }
        assert!(map.slots.is_some());
        assert_eq!(map.entries.len(), 36);
        for step in 1u64..=36 {
            assert_eq!(map.get(&(step * 13)), Some(&(step + 100)));
        }
        assert_eq!(map.get(&9999), None);
    }
}
