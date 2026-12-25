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
pub struct SelectedBlocks(Vec<Arc<BlockEntry>>);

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
    lookup: OnceLock<BlockLookup>, // Cleared on every mutable detach; never shared across mutated clones.
    slot_summary: OnceLock<BlockSlotSummary>, // Cleared on every mutable detach.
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
struct SparseBitSet(Vec<(u32, u64)>);

/// Fast dense bitset accumulator for `BlockLookup` and `BlockSlotSummary`
/// construction. Dense words (`word < 1024`, covering IDs `0..65_536`) take
/// O(1) indexed bit-OR instead of binary-searching and shifting a sorted
/// `Vec<(u32, u64)>` on every instruction operand. Any word `>= 1024` spills
/// into an open-addressed `overflow_words` table (where word `0` marks an empty
/// slot, since every overflow word is `>= 1024`) and is sorted once on
/// `finish()`.
#[derive(Default)]
struct BitSetBuilder {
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
        let word_index = word as usize;
        let bit_mask = 1u64 << (id & 63);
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
        if word_index < Self::MAX_DENSE_WORDS {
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

    fn finish(self) -> SparseBitSet {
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
        SparseBitSet(out)
    }
}

impl SparseBitSet {
    #[inline]
    fn find_word(&self, word: u32) -> Option<usize> {
        let distance = word.checked_sub(self.0.first()?.0)? as usize;
        if self.0.get(distance).is_some_and(|&(id, _)| id == word) {
            Some(distance)
        } else {
            self.0.binary_search_by_key(&word, |&(id, _)| id).ok()
        }
    }

    #[inline]
    fn test(&self, id: u32) -> bool {
        let Some(word_index) = self.find_word(id >> 6) else {
            return false;
        };
        (self.0[word_index].1 & (1u64 << (id & 63))) != 0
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
        let bits = self.0[index].1;
        let mask = 1u64 << (register.0 & 63);
        (bits & mask != 0).then(|| (index, (bits & (mask - 1)).count_ones() as usize))
    }

    #[inline]
    fn max_word_count(&self) -> usize {
        self.0
            .last()
            .map_or(0, |&(word_index, _)| word_index as usize + 1)
    }

    #[inline]
    fn words(&self) -> &[(u32, u64)] {
        &self.0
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
    implicit_use_units: Vec<RegisterUnitId>,
    upward_unit_uses: Vec<RegisterUnitId>,
    unit_kills: Vec<RegisterUnitId>,
    unit_writer_indices: Vec<usize>,
    fixed_views: Vec<register_model::RegisterViewId>,
    instruction_bits: SparseBitSet,
    instruction_ids: Vec<u32>,
    referenced_register_bits: SparseBitSet,
    upward_virtual_uses_bits: SparseBitSet,
    virtual_kills_bits: SparseBitSet,
    has_constraint_operands: bool,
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
            let mut fixed_definition_bits = BitSetBuilder::default();
            let mut materialize_definition_bits = BitSetBuilder::default();
            let mut implicit_use_mask = RegisterMask::EMPTY;
            let mut upward_unit_uses_mask = RegisterMask::EMPTY;
            let mut unit_kills_mask = RegisterMask::EMPTY;
            let mut fixed_views_mask = RegisterMask::EMPTY;
            let mut implicit_use_units = Vec::new();
            let mut upward_unit_uses = Vec::new();
            let mut unit_kills = Vec::new();
            let mut unit_writer_indices = Vec::new();
            let mut fixed_views = Vec::new();
            let mut instruction_bits = BitSetBuilder::default();
            let mut instruction_ids = Vec::with_capacity(self.block.instructions.len());
            let mut referenced_register_bits = BitSetBuilder::default();
            let mut upward_virtual_uses_bits = BitSetBuilder::default();
            let mut virtual_kills_bits = BitSetBuilder::default();
            let mut has_constraint_operands = false;
            let mut copy_affinities = Vec::new();
            let mut has_malformed_copy = false;
            let terminator = crate::terminator_instruction(&self.block.terminator);
            let mut maximum = terminator.id;
            let mut operand_count = Some(terminator.operands.len());
            for (index, instruction) in self.block.instructions.iter().enumerate() {
                maximum = maximum.max(instruction.id);
                operand_count =
                    operand_count.and_then(|total| total.checked_add(instruction.operands.len()));
                instruction_bits.set(instruction.id.0);
                instruction_ids.push(instruction.id.0);
                for &unit in &instruction.implicit_uses {
                    if (unit.0 as usize) < RegisterMask::CAPACITY {
                        let index = usize::from(unit.0);
                        implicit_use_mask.set(index);
                        if !unit_kills_mask.contains(index) {
                            upward_unit_uses_mask.set(index);
                        }
                    } else {
                        implicit_use_units.push(unit);
                        if !unit_kills.contains(&unit) && !upward_unit_uses.contains(&unit) {
                            upward_unit_uses.push(unit);
                        }
                    }
                }
                for &unit in instruction
                    .implicit_defs
                    .iter()
                    .chain(&instruction.clobbers)
                {
                    if (unit.0 as usize) < RegisterMask::CAPACITY {
                        unit_kills_mask.set(usize::from(unit.0));
                    } else if !unit_kills.contains(&unit) {
                        unit_kills.push(unit);
                    }
                }
                if !instruction.clobbers.is_empty() || !instruction.implicit_defs.is_empty() {
                    unit_writer_indices.push(index);
                }
                // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for copy-affinity forms.
                #[allow(clippy::wildcard_enum_match_arm)]
                match instruction.kind {
                    crate::SelectedInstructionKind::CopyI64
                    | crate::SelectedInstructionKind::CopyFloat64
                    | crate::SelectedInstructionKind::Float64ToVector128
                    | crate::SelectedInstructionKind::Vector128ToFloat64
                    | crate::SelectedInstructionKind::PackedCopy128Reg
                    | crate::SelectedInstructionKind::PackedCopy512Reg
                    | crate::SelectedInstructionKind::PackedCopy256Reg => {
                        if let [source, destination] = instruction.operands.as_slice() {
                            if source.virtual_register != destination.virtual_register {
                                copy_affinities.push(CopyAffinity {
                                    block: self.block.id,
                                    instruction: instruction.id,
                                    source: source.virtual_register,
                                    destination: destination.virtual_register,
                                });
                            }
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
                        if let [_, _, source, destination] = instruction.operands.as_slice()
                            && source.virtual_register != destination.virtual_register
                        {
                            copy_affinities.push(CopyAffinity {
                                block: self.block.id,
                                instruction: instruction.id,
                                source: source.virtual_register,
                                destination: destination.virtual_register,
                            });
                        }
                    }
                    crate::SelectedInstructionKind::PackedFmaF32x8Reg
                    | crate::SelectedInstructionKind::PackedBitSelectF32x4Reg
                    | crate::SelectedInstructionKind::PackedBitSelectI16x8Reg => {
                        if let [source, _, _, destination] = instruction.operands.as_slice()
                            && source.virtual_register != destination.virtual_register
                        {
                            copy_affinities.push(CopyAffinity {
                                block: self.block.id,
                                instruction: instruction.id,
                                source: source.virtual_register,
                                destination: destination.virtual_register,
                            });
                        }
                    }
                    _ => {}
                }
                if instruction.kind.is_pure_constant_rematerialization()
                    && let [operand] = instruction.operands.as_slice()
                    && operand.access == register_model::RegisterOperandAccess::Def
                {
                    materialize_definition_bits.set_register(operand.virtual_register);
                }
                for operand in &instruction.operands {
                    if matches!(operand.access, Use | UseDef)
                        && !virtual_kills_bits.test_register(operand.virtual_register)
                    {
                        upward_virtual_uses_bits.set_register(operand.virtual_register);
                    }
                    if operand.access == UseDef
                        || operand.early_clobber
                        || operand.tied_to.is_some()
                    {
                        has_constraint_operands = true;
                    }
                    referenced_register_bits.set_register(operand.virtual_register);
                    if let Some(view) = operand.fixed_view {
                        if (view.0 as usize) < RegisterMask::CAPACITY {
                            fixed_views_mask.set(usize::from(view.0));
                        } else {
                            fixed_views.push(view);
                        }
                        if operand.access != Use {
                            fixed_definition_bits.set_register(operand.virtual_register);
                        }
                    }
                }
                for operand in &instruction.operands {
                    if matches!(
                        operand.access,
                        register_model::RegisterOperandAccess::Def | UseDef
                    ) {
                        virtual_kills_bits.set_register(operand.virtual_register);
                    }
                }
            }
            for &unit in &terminator.implicit_uses {
                if (unit.0 as usize) < RegisterMask::CAPACITY {
                    let index = usize::from(unit.0);
                    implicit_use_mask.set(index);
                    if !unit_kills_mask.contains(index) {
                        upward_unit_uses_mask.set(index);
                    }
                } else {
                    implicit_use_units.push(unit);
                    if !unit_kills.contains(&unit) && !upward_unit_uses.contains(&unit) {
                        upward_unit_uses.push(unit);
                    }
                }
            }
            for &unit in terminator.implicit_defs.iter().chain(&terminator.clobbers) {
                if (unit.0 as usize) < RegisterMask::CAPACITY {
                    unit_kills_mask.set(usize::from(unit.0));
                } else if !unit_kills.contains(&unit) {
                    unit_kills.push(unit);
                }
            }
            for operand in &terminator.operands {
                if matches!(operand.access, Use | UseDef)
                    && !virtual_kills_bits.test_register(operand.virtual_register)
                {
                    upward_virtual_uses_bits.set_register(operand.virtual_register);
                }
                if operand.access == UseDef || operand.early_clobber || operand.tied_to.is_some() {
                    has_constraint_operands = true;
                }
                referenced_register_bits.set_register(operand.virtual_register);
                if let Some(view) = operand.fixed_view {
                    if (view.0 as usize) < RegisterMask::CAPACITY {
                        fixed_views_mask.set(usize::from(view.0));
                    } else {
                        fixed_views.push(view);
                    }
                    if operand.access != Use {
                        fixed_definition_bits.set_register(operand.virtual_register);
                    }
                }
            }
            for operand in &terminator.operands {
                if matches!(
                    operand.access,
                    register_model::RegisterOperandAccess::Def | UseDef
                ) {
                    virtual_kills_bits.set_register(operand.virtual_register);
                }
            }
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
                for binding in &successor.bindings {
                    if let crate::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        referenced_register_bits.set_register(argument);
                        referenced_register_bits.set_register(parameter);
                    }
                }
                for binding in &successor.structural_bindings {
                    match binding.transport {
                        crate::SelectedStructuralTransport::WholeValue { argument, .. } => {
                            referenced_register_bits.set_register(argument);
                        }
                        ScalarReference {
                            base: crate::SelectedAddressBase::Register(argument),
                            ..
                        }
                        | crate::SelectedStructuralTransport::Address {
                            base: crate::SelectedAddressBase::Register(argument),
                            ..
                        } => {
                            referenced_register_bits.set_register(argument);
                        }
                        crate::SelectedStructuralTransport::Unused
                        | crate::SelectedStructuralTransport::ScalarReference { .. }
                        | crate::SelectedStructuralTransport::Address { .. } => {}
                    }
                }
                if let Some(case) = &successor.structural_case {
                    if let crate::SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                    {
                        referenced_register_bits.set_register(pointer);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            crate::SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                referenced_register_bits.set_register(argument);
                                referenced_register_bits.set_register(parameter);
                            }
                            crate::SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                referenced_register_bits.set_register(parameter);
                            }
                            crate::SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
            let has_high_units = !implicit_use_units.is_empty()
                || !upward_unit_uses.is_empty()
                || !unit_kills.is_empty();
            let has_high_views = !fixed_views.is_empty();
            if copy_affinities.len() > 1 && !copy_affinities.is_sorted() {
                copy_affinities.sort_unstable();
            }
            implicit_use_units.extend(implicit_use_mask.iter_ones().map(RegisterUnitId));
            if implicit_use_units.len() > implicit_use_mask.count_ones() as usize
                && !implicit_use_units.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !implicit_use_units.is_sorted() {
                    implicit_use_units.sort_unstable();
                }
                implicit_use_units.dedup();
            }
            upward_unit_uses.extend(upward_unit_uses_mask.iter_ones().map(RegisterUnitId));
            unit_kills.extend(unit_kills_mask.iter_ones().map(RegisterUnitId));
            fixed_views.extend(
                fixed_views_mask
                    .iter_ones()
                    .map(register_model::RegisterViewId),
            );
            if fixed_views.len() > fixed_views_mask.count_ones() as usize
                && !fixed_views.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !fixed_views.is_sorted() {
                    fixed_views.sort_unstable();
                }
                fixed_views.dedup();
            }
            BlockLookup {
                fixed_definition_bits: fixed_definition_bits.finish(),
                materialize_definition_bits: materialize_definition_bits.finish(),
                maximum_instruction: maximum,
                operand_count,
                transport_count,
                implicit_use_mask,
                upward_unit_uses_mask,
                unit_kills_mask,
                fixed_views_mask,
                has_high_units,
                has_high_views,
                implicit_use_units,
                upward_unit_uses,
                unit_kills,
                unit_writer_indices,
                fixed_views,
                instruction_bits: instruction_bits.finish(),
                instruction_ids,
                referenced_register_bits: referenced_register_bits.finish(),
                upward_virtual_uses_bits: upward_virtual_uses_bits.finish(),
                virtual_kills_bits: virtual_kills_bits.finish(),
                has_constraint_operands,
                register_instruction_spans: OnceLock::new(),
                copy_affinities,
                has_malformed_copy,
            }
        })
    }

    fn slot_summary(&self) -> &BlockSlotSummary {
        self.slot_summary.get_or_init(|| {
            let mut slot_summary = BlockSlotSummary::default();
            let mut non_load_register_bits = BitSetBuilder::default();
            let mut loads_register_bits = BitSetBuilder::default();
            for (index, instruction) in self.block.instructions.iter().enumerate() {
                match instruction.kind.slot_ref() {
                    Some(crate::InstructionSlotRef::Frame(crate::FrameSlotAccess {
                        slot: crate::FrameStorageSlotId::Local(target),
                        byte_offset,
                        access,
                    })) => match access {
                        crate::FrameSlotAccessKind::Store { byte_width: 8 } => {
                            if byte_offset != 0 {
                                slot_summary.invalidate(target);
                            } else {
                                slot_summary.events.push(BlockSlotEvent::Store {
                                    slot: target,
                                    index,
                                });
                            }
                            for operand in &instruction.operands {
                                non_load_register_bits.set_register(operand.virtual_register);
                            }
                        }
                        crate::FrameSlotAccessKind::Address => {
                            if byte_offset != 0 {
                                slot_summary.invalidate(target);
                                for operand in &instruction.operands {
                                    non_load_register_bits.set_register(operand.virtual_register);
                                }
                            } else {
                                for operand in &instruction.operands {
                                    if operand.access != Use {
                                        slot_summary.events.push(BlockSlotEvent::FrameAddress {
                                            slot: target,
                                            register: operand.virtual_register,
                                        });
                                    } else {
                                        non_load_register_bits
                                            .set_register(operand.virtual_register);
                                    }
                                }
                            }
                        }
                        crate::FrameSlotAccessKind::Load { byte_width: 8 } => {
                            if byte_offset != 0 {
                                slot_summary.invalidate(target);
                            } else {
                                slot_summary.events.push(BlockSlotEvent::Load {
                                    slot: target,
                                    index,
                                });
                            }
                            for operand in &instruction.operands {
                                non_load_register_bits.set_register(operand.virtual_register);
                            }
                        }
                        crate::FrameSlotAccessKind::Load { .. }
                        | crate::FrameSlotAccessKind::Store { .. } => {
                            slot_summary.invalidate(target);
                            for operand in &instruction.operands {
                                non_load_register_bits.set_register(operand.virtual_register);
                            }
                        }
                    },
                    Some(crate::InstructionSlotRef::DedicatedLocal { slot: target, .. }) => {
                        slot_summary.invalidate(target);
                        for operand in &instruction.operands {
                            non_load_register_bits.set_register(operand.virtual_register);
                        }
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
                            for operand in &instruction.operands {
                                non_load_register_bits.set_register(operand.virtual_register);
                            }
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
            slot_summary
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

    pub fn instruction_block(&self, instruction: SelectedInstructionId) -> Option<usize> {
        self.0
            .iter()
            .position(|entry| entry.lookup().instruction_bits.test(instruction.0))
    }

    /// Same as `instruction_block`, looking in block `likely` first. Registers
    /// mostly follow the order of their definitions, so a caller walking them
    /// passes the block it found last instead of searching from the entry.
    pub fn instruction_block_near(
        &self,
        likely: usize,
        instruction: SelectedInstructionId,
    ) -> Option<usize> {
        if self
            .0
            .get(likely)
            .is_some_and(|entry| entry.lookup().instruction_bits.test(instruction.0))
        {
            return Some(likely);
        }
        self.instruction_block(instruction)
    }

    pub fn instruction_index_in_block(
        &self,
        block_index: usize,
        instruction: SelectedInstructionId,
    ) -> Option<usize> {
        let lookup = self.0.get(block_index)?.lookup();
        if !lookup.instruction_bits.test(instruction.0) {
            return None;
        }
        lookup
            .instruction_ids
            .iter()
            .position(|&id| id == instruction.0)
    }

    pub fn block_implicit_units_and_fixed_views(
        &self,
        block_index: usize,
    ) -> Option<(&[RegisterUnitId], &[register_model::RegisterViewId])> {
        let lookup = self.0.get(block_index)?.lookup();
        Some((&lookup.implicit_use_units, &lookup.fixed_views))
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
        Some((&lookup.upward_unit_uses, &lookup.unit_kills))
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

    pub fn block_has_constraint_operands(&self, block_index: usize) -> bool {
        self.0
            .get(block_index)
            .is_some_and(|entry| entry.lookup().has_constraint_operands)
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
        self.0.iter_mut().map(detach)
    }

    pub fn push(&mut self, block: SelectedBlock) {
        self.0.push(BlockEntry::new(block));
    }

    pub fn extend(&mut self, blocks: impl IntoIterator<Item = SelectedBlock>) {
        self.0.extend(blocks.into_iter().map(BlockEntry::new));
    }

    pub fn truncate(&mut self, length: usize) {
        self.0.truncate(length);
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
        Self(blocks.into_iter().map(BlockEntry::new).collect())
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

    #[test]
    fn spans_count_distinct_instructions_and_follow_block_edits() {
        let register = VirtualRegisterId(u32::MAX);
        let mut instructions: Vec<_> = (0..64)
            .map(|id| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::CopyI64,
                constraint: RegisterConstraintKey::instruction(1),
                operands: ([RegisterOperandAccess::Use, RegisterOperandAccess::Def]
                    .into_iter()
                    .enumerate()
                    .map(|(i, access)| SelectedOperand {
                        operand: i as u16,
                        virtual_register: VirtualRegisterId(0),
                        access,
                        class: RegisterClassId(0),
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            })
            .collect();
        for operand in &mut instructions[2].operands {
            operand.virtual_register = register;
        }
        instructions[63].operands[0].virtual_register = register;
        let mut ret = instructions[0].clone();
        ret.id = SelectedInstructionId(64);
        ret.kind = SelectedInstructionKind::ReturnUnit;
        ret.operands.clear();
        let blocks: SelectedBlocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: ret,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into();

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
        let mut builder = BitSetBuilder::default();
        for reg in [0_u32, 63, 64, 65_535, 65_536, 131_072, u32::MAX] {
            builder.set_register(VirtualRegisterId(reg));
        }
        // Duplicate insertions stay idempotent.
        builder.set_register(VirtualRegisterId(64));
        builder.set_register(VirtualRegisterId(131_072));
        let set = builder.finish();
        assert_eq!(set.0.len(), set.0.capacity());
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
        assert_eq!(overflow_set.0.len(), overflow_set.0.capacity());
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
        assert!(offset_dense.test(640));
        assert!(offset_dense.test(704));
        assert!(offset_dense.test(768));
        assert_eq!(offset_dense.max_word_count(), 13);
    }

    #[test]
    fn scan_span_avoids_materializing_table_and_take_block_contents_preserves_shared_siblings() {
        let target = VirtualRegisterId(7);
        let mk_inst = |id: u32, reg: VirtualRegisterId| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: reg,
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mut ret = mk_inst(64, VirtualRegisterId(0));
        ret.kind = SelectedInstructionKind::ReturnUnit;
        ret.operands.clear();
        let mut instructions: Vec<_> = (0..64)
            .map(|id| mk_inst(id, VirtualRegisterId(1)))
            .collect();
        instructions[2].operands[0].virtual_register = target;
        instructions[30].operands[0].virtual_register = target;
        instructions[61].operands[0].virtual_register = target;
        let original: SelectedBlocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: ret,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into();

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
        let op = |index: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand: index,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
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
        };
        let blocks: SelectedBlocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                inst(
                    0,
                    SelectedInstructionKind::PackedCopy128Reg,
                    vec![
                        op(0, 1, RegisterOperandAccess::Use),
                        op(1, 2, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    1,
                    SelectedInstructionKind::PackedCopy256Reg,
                    vec![
                        op(0, 3, RegisterOperandAccess::Use),
                        op(1, 4, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    2,
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    vec![
                        op(0, 10, RegisterOperandAccess::Use),
                        op(1, 11, RegisterOperandAccess::Use),
                        op(2, 12, RegisterOperandAccess::Use),
                        op(3, 13, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    3,
                    SelectedInstructionKind::PackedFmaF32x8Reg,
                    vec![
                        op(0, 20, RegisterOperandAccess::Use),
                        op(1, 21, RegisterOperandAccess::Use),
                        op(2, 22, RegisterOperandAccess::Use),
                        op(3, 23, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    4,
                    SelectedInstructionKind::PackedBitSelectF32x4Reg,
                    vec![
                        op(0, 30, RegisterOperandAccess::Use),
                        op(1, 31, RegisterOperandAccess::Use),
                        op(2, 32, RegisterOperandAccess::Use),
                        op(3, 33, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    5,
                    SelectedInstructionKind::Float64ToVector128,
                    vec![
                        op(0, 40, RegisterOperandAccess::Use),
                        op(1, 41, RegisterOperandAccess::Def),
                    ],
                ),
                inst(
                    6,
                    SelectedInstructionKind::Vector128ToFloat64,
                    vec![
                        op(0, 42, RegisterOperandAccess::Use),
                        op(1, 43, RegisterOperandAccess::Def),
                    ],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: inst(7, SelectedInstructionKind::ReturnUnit, vec![]),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into();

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
        let op =
            |index: u16,
             reg: u32,
             access: RegisterOperandAccess,
             fixed_view: Option<register_model::RegisterViewId>| SelectedOperand {
                operand: index,
                virtual_register: VirtualRegisterId(reg),
                access,
                class: RegisterClassId(0),
                fixed_view,
                tied_to: None,
                early_clobber: false,
            };
        let inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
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
        };
        let borrowed_ptr = VirtualRegisterId(5);
        let usedef_reg = VirtualRegisterId(9);
        let term_fixed_def = VirtualRegisterId(12);
        let blocks: SelectedBlocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![inst(
                0,
                SelectedInstructionKind::CopyI64,
                vec![op(0, usedef_reg.0, RegisterOperandAccess::UseDef, None)],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: inst(
                    1,
                    SelectedInstructionKind::Jump,
                    vec![op(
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
                            pointer: borrowed_ptr,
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
        }]
        .into();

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
            assert_eq!(uses.contains(usize::from(index)), index < 256);
            assert_eq!(kills, uses);
            assert_eq!(views, uses);
            assert_eq!(upward, RegisterMask::EMPTY);
            let (units, fixed) = changed.block_implicit_units_and_fixed_views(0).unwrap();
            assert_eq!(units, [unit]);
            assert_eq!(fixed, [view]);
        }

        // Borrowed structural-case dispatch pointer must be recorded as a non-load register use.
        let summary = blocks.block_slot_summary(0).unwrap();
        let has_borrowed_ptr = summary
            .non_load_register_words()
            .iter()
            .any(|&(word, mask)| {
                word as usize == (borrowed_ptr.0 as usize) / 64
                    && (mask & (1u64 << (borrowed_ptr.0 % 64))) != 0
            });
        assert!(has_borrowed_ptr);

        // Terminator fixed-view definitions must appear in `has_fixed_definition`.
        assert!(blocks.has_fixed_definition(term_fixed_def));
        assert!(!blocks.has_fixed_definition(usedef_reg));

        // UseDef operands are both upward-exposed uses (when unkilled) and kills.
        let (uses, kills) = blocks.block_virtual_transfer(0).unwrap();
        let test_reg = |words: &[(u32, u64)], reg: VirtualRegisterId| {
            words.iter().any(|&(word, mask)| {
                word as usize == (reg.0 as usize) / 64 && (mask & (1u64 << (reg.0 % 64))) != 0
            })
        };
        assert!(test_reg(uses, usedef_reg));
        assert!(test_reg(kills, usedef_reg));
    }
}
