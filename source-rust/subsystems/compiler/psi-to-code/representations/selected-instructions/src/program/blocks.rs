// Copy-on-write basic-block storage (`SelectedBlocks`) pairing each `SelectedBlock` with lazy `OnceLock` bitset lookups and slot-event summaries.

use crate::CopyAffinity;
use crate::SelectedInstructionKind::Load64;
use crate::SelectedStructuralTransport::ScalarReference;
use crate::{
    SelectedBlock, SelectedInstruction, SelectedInstructionId, SelectedTerminator,
    VirtualRegisterId,
};
use register_model::RegisterMask;
use register_model::RegisterOperandAccess::{Use, UseDef};
use register_model::RegisterUnitId;
use std::fmt;
use std::ops::{Index, IndexMut};
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, Default)]
pub struct SelectedBlocks(
    Vec<Arc<BlockEntry>>,
    OnceLock<crate::FunctionOptFlags>,
    OnceLock<InstructionPositions>,
);

/// Positions exclude terminators. A rewrite can retain a snapshot while changing
/// operands, up to the first insertion, deletion or reordering of instructions.
#[derive(Debug, Clone)]
pub struct InstructionPositions(Arc<[(SelectedInstructionId, usize, usize)]>);

impl InstructionPositions {
    pub(crate) fn build<'a>(blocks: impl Iterator<Item = &'a SelectedBlock>) -> Self {
        let mut rows: Vec<_> = blocks
            .enumerate()
            .flat_map(|(block_index, block)| {
                block
                    .instructions
                    .iter()
                    .enumerate()
                    .map(move |(position, instruction)| (instruction.id, block_index, position))
            })
            .collect();
        rows.sort_unstable();
        Self(rows.into())
    }

    pub fn position(&self, instruction: SelectedInstructionId) -> Option<(usize, usize)> {
        let index = self.0.partition_point(|row| row.0 < instruction);
        let &(id, block, position) = self.0.get(index)?;
        (id == instruction).then_some((block, position))
    }

    pub fn in_block(&self, block: usize, instruction: SelectedInstructionId) -> Option<usize> {
        let index = self
            .0
            .partition_point(|row| (row.0, row.1) < (instruction, block));
        let &(id, owner, position) = self.0.get(index)?;
        (id == instruction && owner == block).then_some(position)
    }
}

impl PartialEq for SelectedBlocks {
    fn eq(&self, other: &Self) -> bool {
        self.0.len() == other.0.len()
            && self
                .0
                .iter()
                .zip(&other.0)
                .all(|(left, right)| Arc::ptr_eq(left, right) || left == right)
    }
}

impl Eq for SelectedBlocks {}

pub struct BlockEntry {
    block: SelectedBlock,
    // Keep the block itself compact through selection and rewriting. Only
    // analyses that query a block allocate its indexes.
    lookup: OnceLock<Box<BlockLookup>>,
    slot_summary: OnceLock<Box<BlockSlotSummary>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockSlotEvent {
    Store {
        slot: crate::LocalStorageSlotId,
        index: usize,
    },
    Load {
        slot: crate::LocalStorageSlotId,
        index: usize,
    },
    FrameAddress {
        slot: crate::LocalStorageSlotId,
        register: VirtualRegisterId,
    },
    Invalidate {
        slot: crate::LocalStorageSlotId,
    },
}

#[derive(Clone, Debug, Default)]
enum SparseBitSet {
    #[default]
    Empty,
    Single((u32, u64)),
    Multiple(Box<[(u32, u64)]>),
}

/// Fast dense bitset accumulator for `BlockLookup` and `BlockSlotSummary`
/// construction. Dense words (`word < 1024`, covering IDs `0..65_536`) take
/// O(1) indexed bit-OR instead of binary-searching and shifting a sorted
/// `Vec<(u32, u64)>` on every instruction operand. Any word `>= 1024` spills
/// into an open-addressed `overflow_words` table (where word `0` marks an empty
/// slot, since every overflow word is `>= 1024`) and is sorted once on
/// `finish()`.
#[derive(Default)]
struct BitSetBuilder {
    // A short block typically touches just one word, even at a high ID.
    first_word: u32,
    first_bits: u64,
    dense: Vec<u64>, // Direct-indexed bitset words for `word < MAX_DENSE_WORDS` (IDs `0..65_536`).
    overflow_words: Vec<(u32, u64)>, // Open-addressed table for `word >= MAX_DENSE_WORDS`; `word == 0` marks empty.
    overflow_occupied: usize,
}

impl BitSetBuilder {
    const MAX_DENSE_WORDS: usize = 1024;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    #[inline]
    fn mix_overflow_word(word: u32) -> usize {
        let mut mixed = word.wrapping_mul(0x9e37_79b9);
        mixed ^= mixed >> 16;
        mixed = mixed.wrapping_mul(0x85eb_ca6b);
        (mixed ^ (mixed >> 13)) as usize
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_words.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_words.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_words = vec![(0u32, 0u64); next_slots];
        for &(word, bits) in &self.overflow_words {
            if word == 0 {
                continue;
            }
            let mut slot_index = Self::mix_overflow_word(word) & mask;
            while next_words[slot_index].0 != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_words[slot_index] = (word, bits);
        }
        self.overflow_words = next_words;
    }

    #[inline]
    fn set(&mut self, id: u32) {
        let word = id >> 6;
        let bit_mask = 1u64 << (id & 63);
        if word == self.first_word || self.first_bits == 0 {
            self.first_word = word;
            self.first_bits |= bit_mask;
            return;
        }
        self.add_word(word, bit_mask);
    }

    #[inline]
    fn add_word(&mut self, word: u32, bit_mask: u64) {
        let word_index = word as usize;
        if word_index < Self::MAX_DENSE_WORDS {
            if word_index >= self.dense.len() {
                self.dense.resize(word_index + 1, 0);
            }
            self.dense[word_index] |= bit_mask;
        } else {
            if (self.overflow_occupied + 1) * 4 > self.overflow_words.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_words.len() - 1;
            let mut slot_index = Self::mix_overflow_word(word) & mask;
            loop {
                let existing_word = self.overflow_words[slot_index].0;
                if existing_word == word {
                    self.overflow_words[slot_index].1 |= bit_mask;
                    return;
                }
                if existing_word == 0 {
                    self.overflow_words[slot_index] = (word, bit_mask);
                    self.overflow_occupied += 1;
                    return;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
    }

    #[inline]
    fn set_register(&mut self, register: VirtualRegisterId) {
        self.set(register.0);
    }

    #[inline]
    fn test(&self, id: u32) -> bool {
        let word = id >> 6;
        let word_index = word as usize;
        let bit_mask = 1u64 << (id & 63);
        if word == self.first_word {
            self.first_bits & bit_mask != 0
        } else if word_index < Self::MAX_DENSE_WORDS {
            self.dense
                .get(word_index)
                .is_some_and(|&bits| (bits & bit_mask) != 0)
        } else if self.overflow_occupied > 0 {
            let mask = self.overflow_words.len() - 1;
            let mut slot_index = Self::mix_overflow_word(word) & mask;
            loop {
                let (existing_word, bits) = self.overflow_words[slot_index];
                if existing_word == word {
                    return (bits & bit_mask) != 0;
                }
                if existing_word == 0 {
                    return false;
                }
                slot_index = (slot_index + 1) & mask;
            }
        } else {
            false
        }
    }

    #[inline]
    fn test_register(&self, register: VirtualRegisterId) -> bool {
        self.test(register.0)
    }

    fn finish(mut self) -> SparseBitSet {
        if self.first_bits == 0 {
            return SparseBitSet::Empty;
        }
        if self.dense.is_empty() && self.overflow_occupied == 0 {
            return SparseBitSet::Single((self.first_word, self.first_bits));
        }
        self.add_word(self.first_word, self.first_bits);
        let dense_active = self.dense.iter().filter(|&&bits| bits != 0).count();
        let mut out = Vec::with_capacity(dense_active + self.overflow_occupied);
        for (word, bits) in self.dense.into_iter().enumerate() {
            if bits != 0 {
                out.push((word as u32, bits));
            }
        }
        if self.overflow_occupied > 0 {
            let overflow_start = out.len();
            for (word, bits) in self.overflow_words {
                if word != 0 {
                    out.push((word, bits));
                }
            }
            if out.len() - overflow_start > 1 {
                out[overflow_start..].sort_unstable_by_key(|&(word, _)| word);
            }
        }
        SparseBitSet::Multiple(out.into_boxed_slice())
    }
}

impl SparseBitSet {
    #[inline]
    fn find_word(&self, word: u32) -> Option<usize> {
        let distance = word.checked_sub(self.words().first()?.0)? as usize;
        if self
            .words()
            .get(distance)
            .is_some_and(|&(id, _)| id == word)
        {
            Some(distance)
        } else {
            self.words().binary_search_by_key(&word, |&(id, _)| id).ok()
        }
    }

    #[inline]
    fn test(&self, id: u32) -> bool {
        let Some(word_index) = self.find_word(id >> 6) else {
            return false;
        };
        (self.words()[word_index].1 & (1u64 << (id & 63))) != 0
    }

    #[inline]
    fn test_register(&self, register: VirtualRegisterId) -> bool {
        self.test(register.0)
    }

    /// Return the stored word and the number of present bits preceding this register.
    /// Adjacent words are directly addressable even when their first ID is large.
    #[inline]
    fn word_and_rank(&self, register: VirtualRegisterId) -> Option<(usize, usize)> {
        let index = self.find_word(register.0 >> 6)?;
        let bits = self.words()[index].1;
        let mask = 1u64 << (register.0 & 63);
        (bits & mask != 0).then(|| (index, (bits & (mask - 1)).count_ones() as usize))
    }

    #[inline]
    fn max_word_count(&self) -> usize {
        self.words()
            .last()
            .map_or(0, |&(word_index, _)| word_index as usize + 1)
    }

    #[inline]
    fn words(&self) -> &[(u32, u64)] {
        match self {
            Self::Empty => &[],
            Self::Single(word) => std::slice::from_ref(word),
            Self::Multiple(words) => words,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct BlockSlotSummary {
    pub events: Vec<BlockSlotEvent>,
    pub loads: Vec<(VirtualRegisterId, usize)>,
    non_load_register_bits: SparseBitSet,
    loads_register_bits: SparseBitSet,
}

impl BlockSlotSummary {
    fn invalidate(&mut self, slot: crate::LocalStorageSlotId) {
        self.events.push(BlockSlotEvent::Invalidate { slot });
    }

    #[inline]
    pub fn non_load_register_words(&self) -> &[(u32, u64)] {
        self.non_load_register_bits.words()
    }

    #[inline]
    pub fn loads_register_words(&self) -> &[(u32, u64)] {
        self.loads_register_bits.words()
    }
}

#[derive(Clone, Copy)]
struct RegisterSpan {
    first: usize,
    last: usize,
    has_interior: bool,
}

impl RegisterSpan {
    fn at(index: usize) -> Self {
        Self {
            first: index,
            last: index,
            has_interior: false,
        }
    }

    fn include(&mut self, index: usize) {
        if index != self.last {
            self.has_interior |= self.first != self.last;
            self.last = index;
        }
    }
}

struct RegisterSpans {
    word_starts: Vec<usize>,
    by_rank: Vec<Option<RegisterSpan>>,
}

impl RegisterSpans {
    fn get(&self, word: usize, rank: usize) -> Option<RegisterSpan> {
        self.by_rank[self.word_starts[word] + rank]
    }

    fn new(registers: &SparseBitSet, instructions: &[SelectedInstruction]) -> Self {
        let mut count = 0;
        let word_starts = registers
            .words()
            .iter()
            .map(|&(_, bits)| {
                let start = count;
                count += bits.count_ones() as usize;
                start
            })
            .collect();
        let mut index = Self {
            word_starts,
            by_rank: vec![None; count],
        };
        for (position, instruction) in instructions.iter().enumerate() {
            for operand in &instruction.operands {
                let (word, rank) = registers
                    .word_and_rank(operand.virtual_register)
                    .expect("the block lookup includes every body operand");
                let slot = &mut index.by_rank[index.word_starts[word] + rank];
                match slot {
                    Some(span) => span.include(position),
                    None => *slot = Some(RegisterSpan::at(position)),
                }
            }
        }
        index
    }
}

// Allocation normally consumes the four masks directly. Expand the lists
// only for an out-of-mask ID or a caller explicitly requesting slices.
#[derive(Default)]
struct UnitLists {
    implicit_use_units: Vec<RegisterUnitId>,
    upward_unit_uses: Vec<RegisterUnitId>,
    unit_kills: Vec<RegisterUnitId>,
    fixed_views: Vec<register_model::RegisterViewId>,
}

impl UnitLists {
    fn including_masks(
        mut self,
        uses: RegisterMask,
        upward: RegisterMask,
        kills: RegisterMask,
        views: RegisterMask,
    ) -> Self {
        self.implicit_use_units
            .extend(uses.iter_ones().map(RegisterUnitId));
        dedup_sorted_after_prefix(&mut self.implicit_use_units, uses.count_ones() as usize);
        self.upward_unit_uses
            .extend(upward.iter_ones().map(RegisterUnitId));
        self.unit_kills
            .extend(kills.iter_ones().map(RegisterUnitId));
        self.fixed_views
            .extend(views.iter_ones().map(register_model::RegisterViewId));
        dedup_sorted_after_prefix(&mut self.fixed_views, views.count_ones() as usize);
        self
    }
}

impl BlockLookup {
    fn lists(&self) -> &UnitLists {
        self.lists.get_or_init(|| {
            UnitLists::default().including_masks(
                self.implicit_use_mask,
                self.upward_unit_uses_mask,
                self.unit_kills_mask,
                self.fixed_views_mask,
            )
        })
    }
}

struct BlockLookup {
    fixed_definition_bits: SparseBitSet,
    materialize_definition_bits: SparseBitSet,
    maximum_instruction: SelectedInstructionId,
    operand_count: Option<usize>,
    transport_count: Option<usize>,
    implicit_use_mask: RegisterMask,
    upward_unit_uses_mask: RegisterMask,
    unit_kills_mask: RegisterMask,
    fixed_views_mask: RegisterMask,
    has_high_units: bool,
    has_high_views: bool,
    lists: OnceLock<UnitLists>,
    unit_writer_indices: Vec<usize>,
    referenced_register_bits: SparseBitSet,
    upward_virtual_uses_bits: SparseBitSet,
    virtual_kills_bits: SparseBitSet,
    has_constraint_operands: bool,
    has_avx512vl_probe: bool,
    pure_copy_indices: Vec<u32>,
    register_instruction_spans: OnceLock<RegisterSpans>,
    copy_affinities: Vec<CopyAffinity>,
    has_malformed_copy: bool,
}

// Detaching a shared `BlockEntry` via `Arc::make_mut` must start with empty
// `OnceLock`s so mutations to the detached block never observe stale caches.
impl Clone for BlockEntry {
    fn clone(&self) -> Self {
        Self {
            block: self.block.clone(),
            lookup: OnceLock::new(),
            slot_summary: OnceLock::new(),
        }
    }
}

struct LookupScratch {
    fixed_definition_bits: BitSetBuilder,
    implicit_use_mask: RegisterMask,
    upward_unit_uses_mask: RegisterMask,
    unit_kills_mask: RegisterMask,
    fixed_views_mask: RegisterMask,
    implicit_use_units: Vec<RegisterUnitId>,
    upward_unit_uses: Vec<RegisterUnitId>,
    unit_kills: Vec<RegisterUnitId>,
    fixed_views: Vec<register_model::RegisterViewId>,
    referenced_register_bits: BitSetBuilder,
    upward_virtual_uses_bits: BitSetBuilder,
    virtual_kills_bits: BitSetBuilder,
    has_constraint_operands: bool,
}

impl LookupScratch {
    fn new() -> Self {
        Self {
            fixed_definition_bits: BitSetBuilder::default(),
            implicit_use_mask: RegisterMask::EMPTY,
            upward_unit_uses_mask: RegisterMask::EMPTY,
            unit_kills_mask: RegisterMask::EMPTY,
            fixed_views_mask: RegisterMask::EMPTY,
            implicit_use_units: Vec::new(),
            upward_unit_uses: Vec::new(),
            unit_kills: Vec::new(),
            fixed_views: Vec::new(),
            referenced_register_bits: BitSetBuilder::default(),
            upward_virtual_uses_bits: BitSetBuilder::default(),
            virtual_kills_bits: BitSetBuilder::default(),
            has_constraint_operands: false,
        }
    }

    fn record(&mut self, instruction: &SelectedInstruction) {
        for &unit in &instruction.implicit_uses {
            if (unit.0 as usize) < RegisterMask::CAPACITY {
                let index = usize::from(unit.0);
                self.implicit_use_mask.set(index);
                if !self.unit_kills_mask.contains(index) {
                    self.upward_unit_uses_mask.set(index);
                }
            } else {
                self.implicit_use_units.push(unit);
                if !self.unit_kills.contains(&unit) && !self.upward_unit_uses.contains(&unit) {
                    self.upward_unit_uses.push(unit);
                }
            }
        }
        for &unit in instruction
            .implicit_defs
            .iter()
            .chain(&instruction.clobbers)
        {
            if (unit.0 as usize) < RegisterMask::CAPACITY {
                self.unit_kills_mask.set(usize::from(unit.0));
            } else if !self.unit_kills.contains(&unit) {
                self.unit_kills.push(unit);
            }
        }
        for operand in &instruction.operands {
            if matches!(operand.access, Use | UseDef)
                && !self
                    .virtual_kills_bits
                    .test_register(operand.virtual_register)
            {
                self.upward_virtual_uses_bits
                    .set_register(operand.virtual_register);
            }
            if operand.access == UseDef || operand.early_clobber || operand.tied_to.is_some() {
                self.has_constraint_operands = true;
            }
            self.referenced_register_bits
                .set_register(operand.virtual_register);
            if let Some(view) = operand.fixed_view {
                if (view.0 as usize) < RegisterMask::CAPACITY {
                    self.fixed_views_mask.set(usize::from(view.0));
                } else {
                    self.fixed_views.push(view);
                }
                if operand.access != Use {
                    self.fixed_definition_bits
                        .set_register(operand.virtual_register);
                }
            }
        }
        for operand in &instruction.operands {
            if matches!(
                operand.access,
                register_model::RegisterOperandAccess::Def | UseDef
            ) {
                self.virtual_kills_bits
                    .set_register(operand.virtual_register);
            }
        }
    }
}

fn dedup_sorted_after_prefix<T: Ord>(items: &mut Vec<T>, prefix_len: usize) {
    if items.len() > prefix_len && !items.windows(2).all(|pair| pair[0] < pair[1]) {
        if !items.is_sorted() {
            items.sort_unstable();
        }
        items.dedup();
    }
}

impl BlockEntry {
    fn new(block: SelectedBlock) -> Arc<Self> {
        Arc::new(Self {
            block,
            lookup: OnceLock::new(),
            slot_summary: OnceLock::new(),
        })
    }

    fn lookup(&self) -> &BlockLookup {
        self.lookup.get_or_init(|| {
            let mut scratch = LookupScratch::new();
            let mut materialize_definition_bits = BitSetBuilder::default();
            let mut unit_writer_indices = Vec::new();
            let mut copy_affinities = Vec::new();
            let mut has_malformed_copy = false;
            let terminator = crate::terminator_instruction(&self.block.terminator);
            let is_avx512vl_probe = |kind: crate::SelectedInstructionKind| {
                matches!(
                    kind,
                    crate::SelectedInstructionKind::RegisterAccess {
                        operation: crate::RegisterOperation::CpuFeatureProbe(
                            target::CpuFeature::X86_64(target::X86TargetFeature::Avx512vl)
                        )
                    }
                )
            };
            let mut has_avx512vl_probe = is_avx512vl_probe(terminator.kind);
            let mut pure_copy_indices = Vec::new();
            let mut maximum = terminator.id;
            let mut operand_count = Some(terminator.operands.len());
            for (index, instruction) in self.block.instructions.iter().enumerate() {
                maximum = maximum.max(instruction.id);
                operand_count =
                    operand_count.and_then(|total| total.checked_add(instruction.operands.len()));
                if !instruction.clobbers.is_empty() || !instruction.implicit_defs.is_empty() {
                    unit_writer_indices.push(index);
                }
                if is_avx512vl_probe(instruction.kind) {
                    has_avx512vl_probe = true;
                }
                if matches!(
                    instruction.kind,
                    crate::SelectedInstructionKind::CopyI64
                        | crate::SelectedInstructionKind::CopyFloat64
                        | crate::SelectedInstructionKind::PackedCopy128Reg
                        | crate::SelectedInstructionKind::PackedCopy256Reg
                        | crate::SelectedInstructionKind::PackedCopy512Reg
                ) {
                    pure_copy_indices
                        .push(u32::try_from(index).expect("block instruction index fits u32"));
                }
                // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for copy-affinity forms.
                let mut push_affinity = |source: VirtualRegisterId, dest: VirtualRegisterId| {
                    if source != dest {
                        copy_affinities.push(CopyAffinity {
                            block: self.block.id,
                            instruction: instruction.id,
                            source,
                            destination: dest,
                        });
                    }
                };
                match instruction.kind {
                    crate::SelectedInstructionKind::CopyI64
                    | crate::SelectedInstructionKind::CopyFloat64
                    | crate::SelectedInstructionKind::Float64ToVector128
                    | crate::SelectedInstructionKind::Vector128ToFloat64
                    | crate::SelectedInstructionKind::PackedCopy128Reg
                    | crate::SelectedInstructionKind::PackedCopy512Reg
                    | crate::SelectedInstructionKind::PackedCopy256Reg => {
                        if let [source, destination] = instruction.operands.as_slice() {
                            push_affinity(source.virtual_register, destination.virtual_register);
                        } else {
                            has_malformed_copy = true;
                        }
                    }
                    crate::SelectedInstructionKind::Vpternlogd128 { .. }
                    | crate::SelectedInstructionKind::Vpternlogd256 { .. }
                    | crate::SelectedInstructionKind::Vpternlogd512 { .. }
                    | crate::SelectedInstructionKind::PackedFmaF32x16
                    | crate::SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
                    | crate::SelectedInstructionKind::PackedFmaF32x4Reg
                    | crate::SelectedInstructionKind::PackedFmaF64x2Reg
                    | crate::SelectedInstructionKind::PackedMulAddI32x4Reg
                    | crate::SelectedInstructionKind::PackedMulSubI32x4Reg
                    | crate::SelectedInstructionKind::PackedMulAddI16x8Reg
                    | crate::SelectedInstructionKind::PackedMulSubI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg
                    | crate::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
                    | crate::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
                        if let [_, _, source, destination] = instruction.operands.as_slice() {
                            push_affinity(source.virtual_register, destination.virtual_register);
                        }
                    }
                    crate::SelectedInstructionKind::PackedFmaF32x8Reg
                    | crate::SelectedInstructionKind::PackedBitSelectF32x4Reg
                    | crate::SelectedInstructionKind::PackedBitSelectI16x8Reg => {
                        if let [source, _, _, destination] = instruction.operands.as_slice() {
                            push_affinity(source.virtual_register, destination.virtual_register);
                        }
                    }
                    crate::SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | crate::SelectedInstructionKind::ScalarFloatBinaryReg { .. }
                    | crate::SelectedInstructionKind::ScalarFloatUnaryReg { .. }
                    | crate::SelectedInstructionKind::ScalarFloatCompareReg { .. }
                    | crate::SelectedInstructionKind::ScalarFloatCompareFlags { .. }
                    | crate::SelectedInstructionKind::FloatResultPolicy { .. }
                    | crate::SelectedInstructionKind::PackedAesEncryptRound
                    | crate::SelectedInstructionKind::PackedAesEncryptLastRound
                    | crate::SelectedInstructionKind::PackedAesDecryptRound
                    | crate::SelectedInstructionKind::PackedAesDecryptLastRound
                    | crate::SelectedInstructionKind::PackedSha256Message1
                    | crate::SelectedInstructionKind::PackedSha256Message2
                    | crate::SelectedInstructionKind::PackedIntegerBinary512 { .. }
                    | crate::SelectedInstructionKind::PackedIntegerUnary512 { .. }
                    | crate::SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
                    | crate::SelectedInstructionKind::PackedBroadcastGpr512 { .. }
                    | crate::SelectedInstructionKind::PackedAddF32x16
                    | crate::SelectedInstructionKind::PackedMulF32x16
                    | crate::SelectedInstructionKind::PackedSha256Rounds2
                    | crate::SelectedInstructionKind::PackedCmpEqU8x16
                    | crate::SelectedInstructionKind::PackedMovemaskU8x16
                    | crate::SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
                    | crate::SelectedInstructionKind::PackedMaterializeZero
                    | crate::SelectedInstructionKind::PackedFromGpr64ZeroExtend
                    | crate::SelectedInstructionKind::PackedBroadcastGpr { .. }
                    | crate::SelectedInstructionKind::PackedToGpr64
                    | crate::SelectedInstructionKind::PackedHighToGpr64
                    | crate::SelectedInstructionKind::PackedLaneToGpr { .. }
                    | crate::SelectedInstructionKind::PackedMovemaskU8x16Reg
                    | crate::SelectedInstructionKind::PackedMovemaskU8x32Reg
                    | crate::SelectedInstructionKind::PackedMovemaskU32x4Reg
                    | crate::SelectedInstructionKind::PackedMovemaskU64x2Reg
                    | crate::SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
                    | crate::SelectedInstructionKind::PackedFromGpr64Pair
                    | crate::SelectedInstructionKind::PackedAddI16x8Reg
                    | crate::SelectedInstructionKind::PackedSubI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
                    | crate::SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
                    | crate::SelectedInstructionKind::PackedAddU8x16Reg
                    | crate::SelectedInstructionKind::PackedMinI16x8Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI16x8Reg
                    | crate::SelectedInstructionKind::PackedBitAndI16x8Reg
                    | crate::SelectedInstructionKind::PackedBitAndNotI16x8Reg
                    | crate::SelectedInstructionKind::PackedAddU32x4Reg
                    | crate::SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
                    | crate::SelectedInstructionKind::PackedBitXorU64x2Reg
                    | crate::SelectedInstructionKind::PackedClmulStepU64x2Reg
                    | crate::SelectedInstructionKind::PackedClmulProductU64x2Reg { .. }
                    | crate::SelectedInstructionKind::PackedUnaryRoundReg { .. }
                    | crate::SelectedInstructionKind::PackedBinaryRoundReg { .. }
                    | crate::SelectedInstructionKind::PackedTernaryRoundReg { .. }
                    | crate::SelectedInstructionKind::PackedClmulXorU64x2Reg
                    | crate::SelectedInstructionKind::PackedAddF32x4Reg
                    | crate::SelectedInstructionKind::PackedSubF32x4Reg
                    | crate::SelectedInstructionKind::PackedMulF32x4Reg
                    | crate::SelectedInstructionKind::PackedAbsDiffI16x8Reg
                    | crate::SelectedInstructionKind::PackedDifferenceReg { .. }
                    | crate::SelectedInstructionKind::PackedMulI16x8Reg
                    | crate::SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
                    | crate::SelectedInstructionKind::PackedBitOrU8x16Reg
                    | crate::SelectedInstructionKind::PackedMulI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
                    | crate::SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
                    | crate::SelectedInstructionKind::PackedSubI32x4Reg
                    | crate::SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
                    | crate::SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                    | crate::SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpEqU8x16Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI8x16Reg
                    | crate::SelectedInstructionKind::PackedBitAndU8x16Reg
                    | crate::SelectedInstructionKind::PackedBitAndU32x4Reg
                    | crate::SelectedInstructionKind::PackedBitAndNotU32x4Reg
                    | crate::SelectedInstructionKind::PackedBitXorU32x4Reg
                    | crate::SelectedInstructionKind::PackedBitOrU32x4Reg
                    | crate::SelectedInstructionKind::PackedSubU8x16Reg
                    | crate::SelectedInstructionKind::PackedMinU8x16Reg
                    | crate::SelectedInstructionKind::PackedMaxU8x16Reg
                    | crate::SelectedInstructionKind::PackedCmpEqU32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI32x4Reg
                    | crate::SelectedInstructionKind::PackedDivF32x4Reg
                    | crate::SelectedInstructionKind::PackedAddF64x2Reg
                    | crate::SelectedInstructionKind::PackedSubF64x2Reg
                    | crate::SelectedInstructionKind::PackedMulF64x2Reg
                    | crate::SelectedInstructionKind::PackedDivF64x2Reg
                    | crate::SelectedInstructionKind::PackedMinF32x4Reg
                    | crate::SelectedInstructionKind::PackedMaxF32x4Reg
                    | crate::SelectedInstructionKind::PackedMinF64x2Reg
                    | crate::SelectedInstructionKind::PackedMaxF64x2Reg
                    | crate::SelectedInstructionKind::PackedNegF32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpEqF32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpLtF32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpLeF32x4Reg
                    | crate::SelectedInstructionKind::PackedCmpEqF64x2Reg
                    | crate::SelectedInstructionKind::PackedCmpLtF64x2Reg
                    | crate::SelectedInstructionKind::PackedCmpLeF64x2Reg
                    | crate::SelectedInstructionKind::PackedMulHighI16x8Reg
                    | crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
                    | crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg
                    | crate::SelectedInstructionKind::PackedAddU64x2Reg
                    | crate::SelectedInstructionKind::PackedSubU64x2Reg
                    | crate::SelectedInstructionKind::PackedMaxI16x8Reg
                    | crate::SelectedInstructionKind::PackedCmpEqI16x8Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddU8x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubU8x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddI8x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubI8x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddI16x8Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubI16x8Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddU16x8Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubU16x8Reg
                    | crate::SelectedInstructionKind::PackedMinI8x16Reg
                    | crate::SelectedInstructionKind::PackedMaxI8x16Reg
                    | crate::SelectedInstructionKind::PackedMinU16x8Reg
                    | crate::SelectedInstructionKind::PackedMaxU16x8Reg
                    | crate::SelectedInstructionKind::PackedMinI32x4Reg
                    | crate::SelectedInstructionKind::PackedMaxI32x4Reg
                    | crate::SelectedInstructionKind::PackedMinU32x4Reg
                    | crate::SelectedInstructionKind::PackedMaxU32x4Reg
                    | crate::SelectedInstructionKind::PackedAvgU8x16Reg
                    | crate::SelectedInstructionKind::PackedAvgU16x8Reg
                    | crate::SelectedInstructionKind::PackedMulHighU16x8Reg
                    | crate::SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
                    | crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg
                    | crate::SelectedInstructionKind::PackedCmpEqU64x2Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI64x2Reg
                    | crate::SelectedInstructionKind::PackedAbsI16x8Reg
                    | crate::SelectedInstructionKind::PackedAbsI8x16Reg
                    | crate::SelectedInstructionKind::PackedAbsI32x4Reg
                    | crate::SelectedInstructionKind::PackedSqrtF32x4Reg
                    | crate::SelectedInstructionKind::PackedSqrtF64x2Reg
                    | crate::SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
                    | crate::SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
                    | crate::SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
                    | crate::SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
                    | crate::SelectedInstructionKind::VZeroUpper
                    | crate::SelectedInstructionKind::PackedMaterializeZero256
                    | crate::SelectedInstructionKind::PackedMaterializeZero512
                    | crate::SelectedInstructionKind::PackedBroadcastGpr256 { .. }
                    | crate::SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
                    | crate::SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
                    | crate::SelectedInstructionKind::PackedSplatF32x8Reg
                    | crate::SelectedInstructionKind::PackedAddF32x8Reg
                    | crate::SelectedInstructionKind::PackedSubF32x8Reg
                    | crate::SelectedInstructionKind::PackedMulF32x8Reg
                    | crate::SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
                    | crate::SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
                    | crate::SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
                    | crate::SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
                    | crate::SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
                    | crate::SelectedInstructionKind::PackedHsumF32x8ToF32Reg
                    | crate::SelectedInstructionKind::PackedAddI16x16Reg
                    | crate::SelectedInstructionKind::PackedSubI16x16Reg
                    | crate::SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
                    | crate::SelectedInstructionKind::PackedAddI32x8Reg
                    | crate::SelectedInstructionKind::PackedSubI32x8Reg
                    | crate::SelectedInstructionKind::PackedMulI32x8Reg
                    | crate::SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
                    | crate::SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
                    | crate::SelectedInstructionKind::PackedMinI32x8Reg
                    | crate::SelectedInstructionKind::PackedMaxI32x8Reg
                    | crate::SelectedInstructionKind::PackedMinI16x16Reg
                    | crate::SelectedInstructionKind::PackedMaxI16x16Reg
                    | crate::SelectedInstructionKind::PackedMinF32x8Reg
                    | crate::SelectedInstructionKind::PackedMaxF32x8Reg
                    | crate::SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
                    | crate::SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI16x16Reg
                    | crate::SelectedInstructionKind::PackedCmpF32x8Reg { .. }
                    | crate::SelectedInstructionKind::PackedAndNotU8x32Reg
                    | crate::SelectedInstructionKind::PackedAbsDiffI16x16Reg
                    | crate::SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
                    | crate::SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
                    | crate::SelectedInstructionKind::PackedAddU8x32Reg
                    | crate::SelectedInstructionKind::PackedSubU8x32Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddU8x32Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubU8x32Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddI16x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubI16x16Reg
                    | crate::SelectedInstructionKind::PackedXorU8x32Reg
                    | crate::SelectedInstructionKind::PackedAndU8x32Reg
                    | crate::SelectedInstructionKind::PackedOrU8x32Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddI8x32Reg
                    | crate::SelectedInstructionKind::PackedSaturatingAddU16x16Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubU16x16Reg
                    | crate::SelectedInstructionKind::PackedCmpEqI16x16Reg
                    | crate::SelectedInstructionKind::PackedAddI64x4Reg
                    | crate::SelectedInstructionKind::PackedSubI64x4Reg
                    | crate::SelectedInstructionKind::PackedCmpEqI64x4Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI64x4Reg
                    | crate::SelectedInstructionKind::PackedSaturatingSubI8x32Reg
                    | crate::SelectedInstructionKind::PackedMinI8x32Reg
                    | crate::SelectedInstructionKind::PackedMaxI8x32Reg
                    | crate::SelectedInstructionKind::PackedCmpGtI8x32Reg
                    | crate::SelectedInstructionKind::PackedMinU8x32Reg
                    | crate::SelectedInstructionKind::PackedMaxU8x32Reg
                    | crate::SelectedInstructionKind::PackedEqualU8x32Reg
                    | crate::SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
                    | crate::SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
                    | crate::SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
                    | crate::SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
                    | crate::SelectedInstructionKind::PackedMulI16x16Reg
                    | crate::SelectedInstructionKind::PackedMulHighI16x16Reg
                    | crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
                    | crate::SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
                    | crate::SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
                    | crate::SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
                    | crate::SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
                    | crate::SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
                    | crate::SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
                    | crate::SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
                    | crate::SelectedInstructionKind::PackedConcatU8x8Reg
                    | crate::SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulHighU8x16ToU16x8Reg
                    | crate::SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg
                    | crate::SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg
                    | crate::SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg
                    | crate::SelectedInstructionKind::PackedCmpGeU16x8Reg
                    | crate::SelectedInstructionKind::PackedCmpGtU16x8Reg
                    | crate::SelectedInstructionKind::PackedSubHalvingU16x8Reg
                    | crate::SelectedInstructionKind::PackedSseBinary128Reg { .. }
                    | crate::SelectedInstructionKind::PackedSseUnary128Reg { .. }
                    | crate::SelectedInstructionKind::PackedSseMaterializeZero
                    | crate::SelectedInstructionKind::PackedSadU8x32Reg
                    | crate::SelectedInstructionKind::PackedAbsI8x32Reg
                    | crate::SelectedInstructionKind::PackedAbsI16x16Reg
                    | crate::SelectedInstructionKind::PackedAbsI32x8Reg
                    | crate::SelectedInstructionKind::PackedMinU16x16Reg
                    | crate::SelectedInstructionKind::PackedMaxU16x16Reg
                    | crate::SelectedInstructionKind::PackedMinU32x8Reg
                    | crate::SelectedInstructionKind::PackedMaxU32x8Reg
                    | crate::SelectedInstructionKind::PackedAbsF32x4Reg
                    | crate::SelectedInstructionKind::PackedAbsF64x2Reg
                    | crate::SelectedInstructionKind::PackedNegF64x2Reg
                    | crate::SelectedInstructionKind::PackedReduceIntReg { .. }
                    | crate::SelectedInstructionKind::PackedReduceFloatReg { .. }
                    | crate::SelectedInstructionKind::MaterializeI64 { .. }
                    | crate::SelectedInstructionKind::Float32ToBits
                    | crate::SelectedInstructionKind::Float64ToBits
                    | crate::SelectedInstructionKind::BitsToFloat32
                    | crate::SelectedInstructionKind::BitsToFloat64
                    | crate::SelectedInstructionKind::SaveFloatingControl { .. }
                    | crate::SelectedInstructionKind::RestoreFloatingControl { .. }
                    | crate::selected_instruction_family!(packed_memory)
                    | crate::selected_instruction_family!(packed_shifts)
                    | crate::selected_instruction_family!(packed_permutation)
                    | crate::selected_instruction_family!(system)
                    | crate::selected_instruction_family!(byte_sequence)
                    | crate::selected_instruction_family!(frame_access)
                    | crate::selected_instruction_family!(memory)
                    | crate::selected_instruction_family!(branch)
                    | crate::selected_instruction_family!(call_return)
                    | crate::selected_instruction_family!(comparison)
                    | crate::selected_instruction_family!(bit_count)
                    | crate::selected_instruction_family!(shift)
                    | crate::selected_instruction_family!(extension)
                    | crate::selected_instruction_family!(bitwise)
                    | crate::selected_instruction_family!(division)
                    | crate::selected_instruction_family!(integer_arithmetic) => {}
                }
                if instruction.kind.is_pure_constant_rematerialization()
                    && let [operand] = instruction.operands.as_slice()
                    && operand.access == register_model::RegisterOperandAccess::Def
                {
                    materialize_definition_bits.set_register(operand.virtual_register);
                }
                scratch.record(instruction);
            }
            scratch.record(terminator);
            let mut transport_count = Some(0usize);
            for successor in crate::terminator_successors(&self.block.terminator) {
                let edge_transports = successor
                    .bindings
                    .len()
                    .checked_add(successor.structural_bindings.len())
                    .and_then(|total| {
                        total.checked_add(
                            successor
                                .structural_case
                                .as_ref()
                                .map_or(0, |case| case.payloads.len().saturating_add(1)),
                        )
                    });
                transport_count = transport_count
                    .zip(edge_transports)
                    .and_then(|(total, edge)| total.checked_add(edge));
                crate::analysis::compaction::successor_registers(successor, |_, register| {
                    scratch.referenced_register_bits.set_register(register);
                });
            }
            let has_high_units = !scratch.implicit_use_units.is_empty()
                || !scratch.upward_unit_uses.is_empty()
                || !scratch.unit_kills.is_empty();
            let has_high_views = !scratch.fixed_views.is_empty();
            if copy_affinities.len() > 1 && !copy_affinities.is_sorted() {
                copy_affinities.sort_unstable();
            }
            let lists = OnceLock::new();
            if has_high_units || has_high_views {
                lists.get_or_init(|| {
                    UnitLists {
                        implicit_use_units: scratch.implicit_use_units,
                        upward_unit_uses: scratch.upward_unit_uses,
                        unit_kills: scratch.unit_kills,
                        fixed_views: scratch.fixed_views,
                    }
                    .including_masks(
                        scratch.implicit_use_mask,
                        scratch.upward_unit_uses_mask,
                        scratch.unit_kills_mask,
                        scratch.fixed_views_mask,
                    )
                });
            }
            Box::new(BlockLookup {
                fixed_definition_bits: scratch.fixed_definition_bits.finish(),
                materialize_definition_bits: materialize_definition_bits.finish(),
                maximum_instruction: maximum,
                operand_count,
                transport_count,
                implicit_use_mask: scratch.implicit_use_mask,
                upward_unit_uses_mask: scratch.upward_unit_uses_mask,
                unit_kills_mask: scratch.unit_kills_mask,
                fixed_views_mask: scratch.fixed_views_mask,
                has_high_units,
                has_high_views,
                lists,
                unit_writer_indices,
                referenced_register_bits: scratch.referenced_register_bits.finish(),
                upward_virtual_uses_bits: scratch.upward_virtual_uses_bits.finish(),
                virtual_kills_bits: scratch.virtual_kills_bits.finish(),
                has_constraint_operands: scratch.has_constraint_operands,
                has_avx512vl_probe,
                pure_copy_indices,
                register_instruction_spans: OnceLock::new(),
                copy_affinities,
                has_malformed_copy,
            })
        })
    }

    fn slot_summary(&self) -> &BlockSlotSummary {
        self.slot_summary.get_or_init(|| {
            let mut slot_summary = BlockSlotSummary::default();
            let mut non_load_register_bits = BitSetBuilder::default();
            let mut loads_register_bits = BitSetBuilder::default();
            let mark_all = |bits: &mut BitSetBuilder, operands: &[crate::SelectedOperand]| {
                for operand in operands {
                    bits.set_register(operand.virtual_register);
                }
            };
            for (index, instruction) in self.block.instructions.iter().enumerate() {
                match instruction.kind.slot_ref() {
                    Some(crate::InstructionSlotRef::Frame(crate::FrameSlotAccess {
                        slot: crate::FrameStorageSlotId::Local(target),
                        byte_offset,
                        access,
                    })) => match access {
                        crate::FrameSlotAccessKind::Store { byte_width: 8 } if byte_offset == 0 => {
                            slot_summary.events.push(BlockSlotEvent::Store {
                                slot: target,
                                index,
                            });
                            mark_all(&mut non_load_register_bits, &instruction.operands);
                        }
                        crate::FrameSlotAccessKind::Load { byte_width: 8 } if byte_offset == 0 => {
                            slot_summary.events.push(BlockSlotEvent::Load {
                                slot: target,
                                index,
                            });
                            mark_all(&mut non_load_register_bits, &instruction.operands);
                        }
                        crate::FrameSlotAccessKind::Address if byte_offset == 0 => {
                            for operand in &instruction.operands {
                                if operand.access != Use {
                                    slot_summary.events.push(BlockSlotEvent::FrameAddress {
                                        slot: target,
                                        register: operand.virtual_register,
                                    });
                                } else {
                                    non_load_register_bits.set_register(operand.virtual_register);
                                }
                            }
                        }
                        crate::FrameSlotAccessKind::Store { .. }
                        | crate::FrameSlotAccessKind::Load { .. }
                        | crate::FrameSlotAccessKind::Address => {
                            slot_summary.invalidate(target);
                            mark_all(&mut non_load_register_bits, &instruction.operands);
                        }
                    },
                    Some(crate::InstructionSlotRef::DedicatedLocal { slot: target, .. }) => {
                        slot_summary.invalidate(target);
                        mark_all(&mut non_load_register_bits, &instruction.operands);
                    }
                    Some(crate::InstructionSlotRef::Frame(_)) | None => {
                        if matches!(instruction.kind, Load64 { byte_offset: 0 }) {
                            for operand in &instruction.operands {
                                if operand.access == Use {
                                    slot_summary.loads.push((operand.virtual_register, index));
                                    loads_register_bits.set_register(operand.virtual_register);
                                } else {
                                    non_load_register_bits.set_register(operand.virtual_register);
                                }
                            }
                        } else {
                            mark_all(&mut non_load_register_bits, &instruction.operands);
                        }
                    }
                }
            }
            let terminator = crate::terminator_instruction(&self.block.terminator);
            if let Some(target) = terminator.kind.local_slot() {
                slot_summary.invalidate(target);
            }
            for operand in &terminator.operands {
                if matches!(terminator.kind, Load64 { byte_offset: 0 }) && operand.access == Use {
                    slot_summary
                        .loads
                        .push((operand.virtual_register, usize::MAX));
                    loads_register_bits.set_register(operand.virtual_register);
                } else {
                    non_load_register_bits.set_register(operand.virtual_register);
                }
            }
            for successor in crate::terminator_successors(&self.block.terminator) {
                for binding in &successor.bindings {
                    if let crate::SelectedValueTransport::Registers { argument, .. } =
                        binding.transport
                    {
                        non_load_register_bits.set_register(argument);
                    }
                }
                for binding in &successor.structural_bindings {
                    match binding.transport {
                        crate::SelectedStructuralTransport::WholeValue {
                            destination,
                            argument,
                            ..
                        } => {
                            slot_summary.invalidate(destination);
                            non_load_register_bits.set_register(argument);
                        }
                        ScalarReference {
                            base, destination, ..
                        }
                        | crate::SelectedStructuralTransport::Address {
                            base, destination, ..
                        } => {
                            slot_summary.invalidate(destination);
                            match base {
                                crate::SelectedAddressBase::Local(base_slot) => {
                                    slot_summary.invalidate(base_slot);
                                }
                                crate::SelectedAddressBase::Register(argument) => {
                                    non_load_register_bits.set_register(argument);
                                }
                            }
                        }
                        crate::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &successor.structural_case {
                    match case.source {
                        crate::SelectedCaseDispatchSource::Local { slot } => {
                            slot_summary.invalidate(slot);
                        }
                        crate::SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                            non_load_register_bits.set_register(pointer);
                        }
                    }
                    for payload in &case.payloads {
                        if let crate::SelectedCasePayloadTransport::Registers { argument, .. } =
                            payload.transport
                        {
                            non_load_register_bits.set_register(argument);
                        }
                    }
                }
            }
            slot_summary.non_load_register_bits = non_load_register_bits.finish();
            slot_summary.loads_register_bits = loads_register_bits.finish();
            Box::new(slot_summary)
        })
    }
}

impl PartialEq for BlockEntry {
    fn eq(&self, other: &Self) -> bool {
        self.block == other.block
    }
}

impl Eq for BlockEntry {}

impl fmt::Debug for BlockEntry {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.block, formatter)
    }
}

// Every mutable block accessor routes through `detach` so even uniquely owned
// entries drop their lazy lookup and slot summaries before mutation.
fn detach(entry: &mut Arc<BlockEntry>) -> &mut SelectedBlock {
    let entry = Arc::make_mut(entry);
    entry.lookup.take();
    entry.slot_summary.take();
    &mut entry.block
}

fn block_of(entry: &Arc<BlockEntry>) -> &SelectedBlock {
    &entry.block
}

impl SelectedBlocks {
    pub(crate) fn opt_flags(&self) -> crate::FunctionOptFlags {
        *self.1.get_or_init(|| {
            let mut flags = crate::FunctionOptFlags::default();
            for block in self {
                flags.include(block, self.len() > 1);
            }
            flags
        })
    }

    pub fn has_fixed_definition(&self, register: VirtualRegisterId) -> bool {
        self.0
            .iter()
            .any(|entry| entry.lookup().fixed_definition_bits.test_register(register))
    }

    pub fn has_materialize_definition(&self, register: VirtualRegisterId) -> bool {
        self.0.iter().any(|entry| {
            entry
                .lookup()
                .materialize_definition_bits
                .test_register(register)
        })
    }

    pub fn maximum_instruction_id(&self) -> Option<SelectedInstructionId> {
        self.0
            .iter()
            .map(|entry| entry.lookup().maximum_instruction)
            .max()
    }

    pub fn total_operand_count(&self) -> Option<usize> {
        self.0.iter().try_fold(0usize, |total, entry| {
            total.checked_add(entry.lookup().operand_count?)
        })
    }

    pub fn total_transport_count(&self) -> Option<usize> {
        self.0.iter().try_fold(0usize, |total, entry| {
            total.checked_add(entry.lookup().transport_count?)
        })
    }

    pub fn max_referenced_register_word_count(&self) -> usize {
        self.0
            .iter()
            .map(|entry| entry.lookup().referenced_register_bits.max_word_count())
            .max()
            .unwrap_or(0)
    }

    pub fn block_register_instruction_span(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> Option<(usize, usize)> {
        self.block_register_instruction_span_detail(block_index, register)
            .map(|(first, last, _)| (first, last))
    }

    pub fn block_register_instruction_span_detail(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> Option<(usize, usize, bool)> {
        let entry = self.0.get(block_index)?;
        let instructions = &entry.block.instructions;
        if instructions.is_empty() {
            return None;
        }
        let lookup = entry.lookup();
        if instructions.len() < 64 {
            return lookup
                .referenced_register_bits
                .test_register(register)
                .then(|| (0, instructions.len() - 1, true));
        }
        let registers = &lookup.referenced_register_bits;
        let (word, rank) = registers.word_and_rank(register)?;
        let spans = lookup
            .register_instruction_spans
            .get_or_init(|| RegisterSpans::new(registers, instructions));
        let span = spans.get(word, rank)?;
        Some((span.first, span.last, span.has_interior))
    }

    /// Compute the instruction span `(first, last, has_interior)` of `register`
    /// in `block_index` without initializing `BlockLookup` or `RegisterSpans`
    /// when they are not already warm. Single-victim spill rewriting mutates
    /// the block immediately after querying one register, so building a
    /// whole-block `RegisterSpans` table on each spill turns a batch of spills
    /// into repeated `O(instructions)` rebuilds.
    pub fn scan_register_instruction_span_detail(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> Option<(usize, usize, bool)> {
        let entry = self.0.get(block_index)?;
        let instructions = &entry.block.instructions;
        if instructions.is_empty() {
            return None;
        }
        if let Some(lookup) = entry.lookup.get() {
            let registers = &lookup.referenced_register_bits;
            let (word, rank) = registers.word_and_rank(register)?;
            if instructions.len() < 64 {
                return Some((0, instructions.len() - 1, true));
            }
            if let Some(spans) = lookup.register_instruction_spans.get() {
                let span = spans.get(word, rank)?;
                return Some((span.first, span.last, span.has_interior));
            }
        }
        let mut span: Option<RegisterSpan> = None;
        for (position, instruction) in instructions.iter().enumerate() {
            if instruction
                .operands
                .iter()
                .any(|operand| operand.virtual_register == register)
            {
                match &mut span {
                    Some(existing) => existing.include(position),
                    None => span = Some(RegisterSpan::at(position)),
                }
            }
        }
        span.map(|span| (span.first, span.last, span.has_interior))
    }

    pub fn replace_block_contents(
        &mut self,
        index: usize,
        instructions: Vec<SelectedInstruction>,
        terminator: SelectedTerminator,
    ) {
        self.invalidate_indexes();
        let entry = &self.0[index];
        let id = entry.block.id;
        let origin = entry.block.origin;
        self.0[index] = BlockEntry::new(SelectedBlock {
            id,
            origin,
            instructions,
            terminator,
        });
    }

    /// Extract a block's instructions and terminator for rewriting. When the
    /// block entry is uniquely owned (`Arc::strong_count == 1`), moves
    /// `instructions` out in O(1) without cloning any `SelectedInstruction`;
    /// otherwise clones them. Callers must restore the block with
    /// `replace_block_contents`.
    pub fn take_block_contents(
        &mut self,
        index: usize,
    ) -> (
        crate::SelectedBlockId,
        Vec<SelectedInstruction>,
        SelectedTerminator,
    ) {
        self.invalidate_indexes();
        if let Some(entry) = Arc::get_mut(&mut self.0[index]) {
            entry.lookup.take();
            entry.slot_summary.take();
            (
                entry.block.id,
                std::mem::take(&mut entry.block.instructions),
                entry.block.terminator.clone(),
            )
        } else {
            let block = &self.0[index].block;
            (
                block.id,
                block.instructions.clone(),
                block.terminator.clone(),
            )
        }
    }

    fn invalidate_indexes(&mut self) {
        self.1.take();
        self.2.take();
    }

    pub fn instruction_positions(&self) -> &InstructionPositions {
        self.2
            .get_or_init(|| InstructionPositions::build(self.iter()))
    }

    pub fn instruction_block(&self, instruction: SelectedInstructionId) -> Option<usize> {
        self.instruction_positions()
            .position(instruction)
            .map(|(block, _)| block)
    }

    pub fn instruction_index_in_block(
        &self,
        block_index: usize,
        instruction: SelectedInstructionId,
    ) -> Option<usize> {
        self.instruction_positions()
            .in_block(block_index, instruction)
    }

    pub fn instruction_in_block(
        &self,
        block_index: usize,
        instruction: SelectedInstructionId,
    ) -> Option<&SelectedInstruction> {
        let position = self.instruction_index_in_block(block_index, instruction)?;
        self[block_index].instructions.get(position)
    }

    pub fn block_implicit_units_and_fixed_views(
        &self,
        block_index: usize,
    ) -> Option<(&[RegisterUnitId], &[register_model::RegisterViewId])> {
        let lookup = self.0.get(block_index)?.lookup();
        let lists = lookup.lists();
        Some((&lists.implicit_use_units, &lists.fixed_views))
    }

    pub fn block_unit_masks(
        &self,
        block_index: usize,
    ) -> Option<(
        RegisterMask,
        RegisterMask,
        RegisterMask,
        RegisterMask,
        bool,
        bool,
    )> {
        let lookup = self.0.get(block_index)?.lookup();
        Some((
            lookup.implicit_use_mask,
            lookup.upward_unit_uses_mask,
            lookup.unit_kills_mask,
            lookup.fixed_views_mask,
            lookup.has_high_units,
            lookup.has_high_views,
        ))
    }

    pub fn block_copy_affinities(&self, block_index: usize) -> Option<(&[CopyAffinity], bool)> {
        let lookup = self.0.get(block_index)?.lookup();
        Some((&lookup.copy_affinities, lookup.has_malformed_copy))
    }

    pub fn block_unit_transfer(
        &self,
        block_index: usize,
    ) -> Option<(&[RegisterUnitId], &[RegisterUnitId])> {
        let lookup = self.0.get(block_index)?.lookup();
        let lists = lookup.lists();
        Some((&lists.upward_unit_uses, &lists.unit_kills))
    }

    pub fn block_virtual_transfer(
        &self,
        block_index: usize,
    ) -> Option<(&[(u32, u64)], &[(u32, u64)])> {
        let lookup = self.0.get(block_index)?.lookup();
        Some((
            lookup.upward_virtual_uses_bits.words(),
            lookup.virtual_kills_bits.words(),
        ))
    }

    /// Returns virtual uses/kills, inline unit masks, high-unit flag, and
    /// maximum referenced virtual-register word count from one `BlockLookup`
    /// probe instead of three separate `OnceLock` loads per block.
    pub fn block_flow_transfer(
        &self,
        block_index: usize,
    ) -> Option<(
        &[(u32, u64)],
        &[(u32, u64)],
        RegisterMask,
        RegisterMask,
        bool,
        usize,
    )> {
        let lookup = self.0.get(block_index)?.lookup();
        Some((
            lookup.upward_virtual_uses_bits.words(),
            lookup.virtual_kills_bits.words(),
            lookup.upward_unit_uses_mask,
            lookup.unit_kills_mask,
            lookup.has_high_units,
            lookup.referenced_register_bits.max_word_count(),
        ))
    }

    pub fn block_has_constraint_operands(&self, block_index: usize) -> bool {
        self.0
            .get(block_index)
            .is_some_and(|entry| entry.lookup().has_constraint_operands)
    }

    pub fn block_has_avx512vl_probe(&self, block_index: usize) -> bool {
        let Some(entry) = self.0.get(block_index) else {
            return false;
        };
        if let Some(lookup) = entry.lookup.get() {
            return lookup.has_avx512vl_probe;
        }
        let is_probe = |kind: crate::SelectedInstructionKind| {
            matches!(
                kind,
                crate::SelectedInstructionKind::RegisterAccess {
                    operation: crate::RegisterOperation::CpuFeatureProbe(
                        target::CpuFeature::X86_64(target::X86TargetFeature::Avx512vl)
                    )
                }
            )
        };
        entry
            .block
            .instructions
            .iter()
            .any(|instruction| is_probe(instruction.kind))
            || is_probe(crate::terminator_instruction(&entry.block.terminator).kind)
    }

    pub fn has_avx512vl_probe(&self) -> bool {
        (0..self.0.len()).any(|block_index| self.block_has_avx512vl_probe(block_index))
    }

    pub fn block_pure_copy_indices(&self, block_index: usize) -> Option<&[u32]> {
        self.0
            .get(block_index)?
            .lookup
            .get()
            .map(|lookup| lookup.pure_copy_indices.as_slice())
    }

    pub fn block_unit_writer_indices(&self, block_index: usize) -> Option<&[usize]> {
        Some(&self.0.get(block_index)?.lookup().unit_writer_indices)
    }

    pub fn block_slot_summary(&self, block_index: usize) -> Option<&BlockSlotSummary> {
        Some(self.0.get(block_index)?.slot_summary())
    }

    pub fn block_references_register(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> bool {
        self.0.get(block_index).is_some_and(|entry| {
            entry
                .lookup()
                .referenced_register_bits
                .test_register(register)
        })
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<&SelectedBlock> {
        self.0.get(index).map(block_of)
    }

    pub fn get_mut(&mut self, index: usize) -> Option<&mut SelectedBlock> {
        self.invalidate_indexes();
        self.0.get_mut(index).map(detach)
    }

    pub fn first(&self) -> Option<&SelectedBlock> {
        self.get(0)
    }

    pub fn last(&self) -> Option<&SelectedBlock> {
        self.0.last().map(block_of)
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &SelectedBlock> + DoubleEndedIterator {
        self.0.iter().map(block_of)
    }

    pub fn iter_mut(
        &mut self,
    ) -> impl ExactSizeIterator<Item = &mut SelectedBlock> + DoubleEndedIterator {
        self.invalidate_indexes();
        self.0.iter_mut().map(detach)
    }

    pub fn push(&mut self, block: SelectedBlock) {
        self.invalidate_indexes();
        self.0.push(BlockEntry::new(block));
    }

    pub fn extend(&mut self, blocks: impl IntoIterator<Item = SelectedBlock>) {
        self.invalidate_indexes();
        self.0.extend(blocks.into_iter().map(BlockEntry::new));
    }

    pub fn truncate(&mut self, length: usize) {
        self.invalidate_indexes();
        self.0.truncate(length);
    }

    pub fn retain_indexed<F: FnMut(usize, &SelectedBlock) -> bool>(&mut self, mut keep: F) {
        let mut block_index = 0usize;
        self.invalidate_indexes();
        self.0.retain(|entry| {
            let keep_entry = keep(block_index, &entry.block);
            block_index += 1;
            keep_entry
        });
    }

    #[cfg(test)]
    pub fn shares_block_storage(&self, other: &Self, index: usize) -> bool {
        self.0
            .get(index)
            .zip(other.0.get(index))
            .is_some_and(|(left, right)| Arc::ptr_eq(left, right))
    }
}

impl From<Vec<SelectedBlock>> for SelectedBlocks {
    fn from(blocks: Vec<SelectedBlock>) -> Self {
        blocks.into_iter().collect()
    }
}

impl FromIterator<SelectedBlock> for SelectedBlocks {
    fn from_iter<T: IntoIterator<Item = SelectedBlock>>(blocks: T) -> Self {
        Self(
            blocks.into_iter().map(BlockEntry::new).collect(),
            OnceLock::new(),
            OnceLock::new(),
        )
    }
}

impl Index<usize> for SelectedBlocks {
    type Output = SelectedBlock;

    fn index(&self, index: usize) -> &Self::Output {
        block_of(&self.0[index])
    }
}

impl IndexMut<usize> for SelectedBlocks {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        self.invalidate_indexes();
        detach(&mut self.0[index])
    }
}

impl<'storage> IntoIterator for &'storage SelectedBlocks {
    type Item = &'storage SelectedBlock;
    type IntoIter = std::iter::Map<
        std::slice::Iter<'storage, Arc<BlockEntry>>,
        fn(&'storage Arc<BlockEntry>) -> &'storage SelectedBlock,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(block_of)
    }
}

impl<'storage> IntoIterator for &'storage mut SelectedBlocks {
    type Item = &'storage mut SelectedBlock;
    type IntoIter = std::iter::Map<
        std::slice::IterMut<'storage, Arc<BlockEntry>>,
        fn(&'storage mut Arc<BlockEntry>) -> &'storage mut SelectedBlock,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.invalidate_indexes();
        self.0.iter_mut().map(detach)
    }
}

#[cfg(test)]
mod span_tests {
    use super::*;
    use crate::{
        SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use semantic_vocabulary::{BlockId, EdgeId};

    fn mk_op(
        operand: u16,
        register: u32,
        access: RegisterOperandAccess,
        fixed_view: Option<register_model::RegisterViewId>,
    ) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(register),
            access,
            class: RegisterClassId(0),
            fixed_view,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn mk_inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(1),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn mk_single_block(
        instructions: Vec<SelectedInstruction>,
        terminator: SelectedTerminator,
    ) -> SelectedBlocks {
        vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator,
        }]
        .into()
    }

    fn mk_return_unit(id: u32) -> SelectedTerminator {
        SelectedTerminator::Return {
            instruction: mk_inst(id, SelectedInstructionKind::ReturnUnit, vec![]),
            psi_return_edge: EdgeId::new(1).unwrap(),
        }
    }

    #[test]
    fn positions_follow_rewrites_without_changing_shared_blocks() {
        let instruction = |id| mk_inst(id, SelectedInstructionKind::CopyI64, vec![]);
        let original = mk_single_block(
            vec![instruction(u32::MAX), instruction(3)],
            mk_return_unit(4),
        );
        let high = SelectedInstructionId(u32::MAX);
        assert_eq!(original.instruction_index_in_block(0, high), Some(0));
        assert_eq!(original.instruction_index_in_block(1, high), None);
        assert_eq!(original.instruction_block(SelectedInstructionId(4)), None);
        let mut rewritten = original.clone();
        rewritten[0].instructions.reverse();
        assert_eq!(rewritten.instruction_index_in_block(0, high), Some(1));
        assert_eq!(original.instruction_index_in_block(0, high), Some(0));
        rewritten.get_mut(0).unwrap().instructions.pop();
        assert_eq!(rewritten.instruction_block(high), None);
        rewritten.replace_block_contents(0, vec![instruction(8)], mk_return_unit(9));
        assert_eq!(
            rewritten
                .instruction_positions()
                .position(SelectedInstructionId(8)),
            Some((0, 0))
        );
        rewritten.take_block_contents(0);
        assert_eq!(rewritten.instruction_block(SelectedInstructionId(8)), None);
    }

    fn has_word_bit(words: &[(u32, u64)], virtual_register_id: VirtualRegisterId) -> bool {
        words.iter().any(|&(word, mask)| {
            word as usize == (virtual_register_id.0 as usize) / 64
                && (mask & (1u64 << (virtual_register_id.0 % 64))) != 0
        })
    }

    #[test]
    fn spans_count_distinct_instructions_and_follow_block_edits() {
        let register = VirtualRegisterId(u32::MAX);
        let mut instructions: Vec<_> = (0..64)
            .map(|id| {
                mk_inst(
                    id,
                    SelectedInstructionKind::CopyI64,
                    vec![
                        mk_op(0, 0, RegisterOperandAccess::Use, None),
                        mk_op(1, 0, RegisterOperandAccess::Def, None),
                    ],
                )
            })
            .collect();
        for operand in &mut instructions[2].operands {
            operand.virtual_register = register;
        }
        instructions[63].operands[0].virtual_register = register;
        let blocks = mk_single_block(instructions, mk_return_unit(64));

        let lookup = blocks.0[0].lookup();
        assert!(lookup.register_instruction_spans.get().is_none());
        assert_eq!(
            blocks.block_register_instruction_span(0, VirtualRegisterId(1)),
            None
        );
        assert!(lookup.register_instruction_spans.get().is_none());
        assert_eq!(
            blocks.block_register_instruction_span_detail(0, register),
            Some((2, 63, false))
        );
        let mut sparse = blocks.clone();
        let mut terminator_only = sparse[0].instructions[0].operands[0];
        terminator_only.virtual_register = VirtualRegisterId(4096);
        crate::terminator_instruction_mut(&mut sparse[0].terminator)
            .operands
            .push(terminator_only);
        for (position, register) in [(5, 128), (6, 191), (7, 128)] {
            sparse[0].instructions[position].operands[0].virtual_register =
                VirtualRegisterId(register);
        }
        for (register, expected) in [
            (128, Some((5, 7, false))),
            (191, Some((6, 6, false))),
            (190, None),
            (4096, None),
        ] {
            assert_eq!(
                sparse.block_register_instruction_span_detail(0, VirtualRegisterId(register)),
                expected
            );
        }
        let index = sparse.0[0]
            .lookup()
            .register_instruction_spans
            .get()
            .unwrap();
        assert_eq!(index.by_rank.len(), 5);
        let mut edited = blocks.clone();
        edited[0].instructions[10].operands[1].virtual_register = register;
        assert_eq!(
            edited.block_register_instruction_span_detail(0, register),
            Some((2, 63, true))
        );
        assert_eq!(
            blocks.block_register_instruction_span_detail(0, register),
            Some((2, 63, false))
        );
        edited[0].instructions.pop();
        assert_eq!(
            edited.block_register_instruction_span_detail(0, register),
            Some((0, 62, true))
        );
    }

    #[test]
    fn bit_set_builder_handles_dense_and_sparse_registers() {
        for first in [0, 64, 8192, 65_536, u32::MAX - 63] {
            let mut builder = BitSetBuilder::default();
            builder.set(first);
            builder.set(first + 63);
            assert!(builder.test(first));
            assert!(!builder.test(first + 1));
            assert_eq!(builder.finish().words(), &[(first >> 6, 1 | (1 << 63))]);
        }

        let mut builder = BitSetBuilder::default();
        for reg in [0_u32, 63, 64, 65_535, 65_536, 131_072, u32::MAX] {
            builder.set_register(VirtualRegisterId(reg));
        }
        // Duplicate insertions stay idempotent.
        builder.set_register(VirtualRegisterId(64));
        builder.set_register(VirtualRegisterId(131_072));
        let set = builder.finish();
        assert_eq!(set.words().len(), 6);
        assert_eq!(set.word_and_rank(VirtualRegisterId(0)), Some((0, 0)));
        assert_eq!(set.word_and_rank(VirtualRegisterId(63)), Some((0, 1)));
        assert_eq!(set.word_and_rank(VirtualRegisterId(64)), Some((1, 0)));
        assert_eq!(set.word_and_rank(VirtualRegisterId(1)), None);
        for reg in [0_u32, 63, 64, 65_535, 65_536, 131_072, u32::MAX] {
            assert!(set.test_register(VirtualRegisterId(reg)));
        }
        for absent in [1_u32, 62, 65, 65_534, 65_537, 131_071, u32::MAX - 1] {
            assert!(!set.test_register(VirtualRegisterId(absent)));
        }

        // Overflow-only builder handles descending sparse IDs across table growth and sorts once on finish.
        let mut overflow_only = BitSetBuilder::default();
        for offset in (0..40u32).rev() {
            let reg = 131_072 + offset * 128;
            overflow_only.set_register(VirtualRegisterId(reg));
            assert!(overflow_only.test_register(VirtualRegisterId(reg)));
            assert!(!overflow_only.test_register(VirtualRegisterId(reg + 1)));
        }
        let overflow_set = overflow_only.finish();
        assert_eq!(overflow_set.words().len(), 40);
        assert!(overflow_set.words().is_sorted_by_key(|&(word, _)| word));
        for offset in 0..40u32 {
            let reg = 131_072 + offset * 128;
            assert!(overflow_set.test_register(VirtualRegisterId(reg)));
            assert!(!overflow_set.test_register(VirtualRegisterId(reg + 1)));
        }
        assert!(!overflow_set.test_register(VirtualRegisterId(0)));

        // Offset contiguous words hit the O(1) distance fast path in `find_word`.
        let mut offset_builder = BitSetBuilder::default();
        for reg in [640_u32, 704, 768] {
            offset_builder.set(reg);
        }
        let offset_dense = offset_builder.finish();
        assert!(!offset_dense.test(639));
        assert!(offset_dense.test(640) && offset_dense.test(704) && offset_dense.test(768));
        assert_eq!(offset_dense.max_word_count(), 13);
    }

    #[test]
    fn scan_span_avoids_materializing_table_and_take_block_contents_preserves_shared_siblings() {
        let target = VirtualRegisterId(7);
        let mut instructions: Vec<_> = (0..64)
            .map(|id| {
                mk_inst(
                    id,
                    SelectedInstructionKind::CopyI64,
                    vec![mk_op(0, 1, RegisterOperandAccess::Use, None)],
                )
            })
            .collect();
        for position in [2, 30, 61] {
            instructions[position].operands[0].virtual_register = target;
        }
        let original = mk_single_block(instructions, mk_return_unit(64));

        // Direct scan does not initialize BlockLookup or RegisterSpans on a cold block.
        assert_eq!(
            original.scan_register_instruction_span_detail(0, target),
            Some((2, 61, true))
        );
        assert!(original.0[0].lookup.get().is_none());
        // Once the span table is built, both entry points agree.
        assert_eq!(
            original.block_register_instruction_span_detail(0, target),
            Some((2, 61, true))
        );
        assert!(
            original.0[0]
                .lookup()
                .register_instruction_spans
                .get()
                .is_some()
        );
        assert_eq!(
            original.scan_register_instruction_span_detail(0, target),
            Some((2, 61, true))
        );

        // Taking contents from a shared clone leaves the original untouched.
        let mut shared_copy = original.clone();
        let (block_id, mut taken_insns, taken_term) = shared_copy.take_block_contents(0);
        assert_eq!(block_id, SelectedBlockId(0));
        assert_eq!(taken_insns.len(), 64);
        assert_eq!(original[0].instructions.len(), 64);
        taken_insns.pop();
        shared_copy.replace_block_contents(0, taken_insns, taken_term);
        assert_eq!(shared_copy[0].instructions.len(), 63);
        assert_eq!(original[0].instructions.len(), 64);

        // Taking contents from a uniquely owned block moves the Vec without cloning.
        let ptr_before = shared_copy[0].instructions.as_ptr();
        let (_, moved_insns, moved_term) = shared_copy.take_block_contents(0);
        assert_eq!(moved_insns.as_ptr(), ptr_before);
        shared_copy.replace_block_contents(0, moved_insns, moved_term);
        assert_eq!(shared_copy[0].instructions.as_ptr(), ptr_before);
    }

    #[test]
    fn block_copy_affinities_cover_packed_copies_fma_and_bit_select() {
        let op = |index: u16, reg: u32, access| mk_op(index, reg, access, None);
        let unary_pair = |id, kind, src, dst| {
            mk_inst(
                id,
                kind,
                vec![
                    op(0, src, RegisterOperandAccess::Use),
                    op(1, dst, RegisterOperandAccess::Def),
                ],
            )
        };
        let quad = |id, kind, base| {
            mk_inst(
                id,
                kind,
                vec![
                    op(0, base, RegisterOperandAccess::Use),
                    op(1, base + 1, RegisterOperandAccess::Use),
                    op(2, base + 2, RegisterOperandAccess::Use),
                    op(3, base + 3, RegisterOperandAccess::Def),
                ],
            )
        };
        let blocks = mk_single_block(
            vec![
                unary_pair(0, SelectedInstructionKind::PackedCopy128Reg, 1, 2),
                unary_pair(1, SelectedInstructionKind::PackedCopy256Reg, 3, 4),
                quad(2, SelectedInstructionKind::PackedFmaF32x4Reg, 10),
                quad(3, SelectedInstructionKind::PackedFmaF32x8Reg, 20),
                quad(4, SelectedInstructionKind::PackedBitSelectF32x4Reg, 30),
                unary_pair(5, SelectedInstructionKind::Float64ToVector128, 40, 41),
                unary_pair(6, SelectedInstructionKind::Vector128ToFloat64, 42, 43),
            ],
            mk_return_unit(7),
        );

        let (affinities, malformed) = blocks.block_copy_affinities(0).unwrap();
        assert!(!malformed);
        let pairs: Vec<(u32, u32, u32)> = affinities
            .iter()
            .map(|a| (a.instruction.0, a.source.0, a.destination.0))
            .collect();
        assert_eq!(
            pairs,
            vec![
                (0, 1, 2),
                (1, 3, 4),
                (2, 12, 13),
                (3, 20, 23),
                (4, 30, 33),
                (5, 40, 41),
                (6, 42, 43),
            ]
        );
    }

    #[test]
    fn slot_summary_tracks_borrowed_case_pointer_and_lookup_tracks_usedef_and_terminator_fixed_defs()
     {
        let borrowed_pointer = VirtualRegisterId(5);
        let usedef_register = VirtualRegisterId(9);
        let term_fixed_def = VirtualRegisterId(12);
        let blocks = mk_single_block(
            vec![mk_inst(
                0,
                SelectedInstructionKind::CopyI64,
                vec![mk_op(
                    0,
                    usedef_register.0,
                    RegisterOperandAccess::UseDef,
                    None,
                )],
            )],
            SelectedTerminator::Jump {
                instruction: mk_inst(
                    1,
                    SelectedInstructionKind::Jump,
                    vec![mk_op(
                        0,
                        term_fixed_def.0,
                        RegisterOperandAccess::Def,
                        Some(register_model::RegisterViewId(2)),
                    )],
                ),
                successor: crate::SelectedSuccessor {
                    role: crate::SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(0),
                    source_target: BlockId::new(1).unwrap(),
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: Some(crate::SelectedStructuralCaseEdge {
                        source: crate::SelectedCaseDispatchSource::Borrowed {
                            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                            pointer: borrowed_pointer,
                            byte_size: 8,
                        },
                        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        case_tag: 0,
                        payloads: vec![],
                        cleanup_actions: vec![],
                    }),
                    work: vec![],
                },
            },
        );

        for index in [63, 64, 65, 127, 128, 129, 163, 164, 169, 255, 256, 257] {
            let mut changed = blocks.clone();
            let unit = RegisterUnitId(index);
            let view = register_model::RegisterViewId(index);
            let block = &mut changed[0];
            block.instructions[0].implicit_defs.push(unit);
            block.instructions[0].operands[0].fixed_view = Some(view);
            let terminator = crate::terminator_instruction_mut(&mut block.terminator);
            terminator.implicit_uses.extend([unit, unit]);
            terminator.operands[0].fixed_view = Some(view);
            let (uses, upward, kills, views, high_units, high_views) =
                changed.block_unit_masks(0).unwrap();
            assert_eq!((high_units, high_views), (index >= 256, index >= 256));
            assert_eq!(changed.0[0].lookup().lists.get().is_some(), index >= 256);
            assert_eq!(uses.contains(usize::from(index)), index < 256);
            assert_eq!(kills, uses);
            assert_eq!(views, uses);
            assert_eq!(upward, RegisterMask::EMPTY);
            let (units, fixed) = changed.block_implicit_units_and_fixed_views(0).unwrap();
            assert_eq!(units, [unit]);
            assert_eq!(fixed, [view]);
            let (upward_units, killed_units) = changed.block_unit_transfer(0).unwrap();
            assert!(upward_units.is_empty());
            assert_eq!(killed_units, [unit]);
        }

        // Borrowed structural-case dispatch pointer must be recorded as a non-load register use.
        let summary = blocks.block_slot_summary(0).unwrap();
        assert!(has_word_bit(
            summary.non_load_register_words(),
            borrowed_pointer
        ));

        // Terminator fixed-view definitions must appear in `has_fixed_definition`.
        assert!(blocks.has_fixed_definition(term_fixed_def));
        assert!(!blocks.has_fixed_definition(usedef_register));

        // UseDef operands are both upward-exposed uses (when unkilled) and kills.
        let (uses, kills) = blocks.block_virtual_transfer(0).unwrap();
        assert!(has_word_bit(uses, usedef_register));
        assert!(has_word_bit(kills, usedef_register));
    }
}
