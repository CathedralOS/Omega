// Scalar array establishment lowering and contiguous shared byte-slice aliasing analysis
// so `[u8; N]` arrays read sequentially from an immutable `@[u8]` view alias its backing bytes directly.

use super::super::{Builder, local_storage};
use super::place_aliasing::PlaceAliasingFacts;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use calling_conventions::terminal_layout::ScalarArrayStorage;
use legalized_operations::LegalizedScalarInstructionKind as Kind;
use semantic_vocabulary::{
    ClosedIntegerType, ClosedScalarType, IntegerSign, IntegerValue, OperationId, PlaceId, ValueId,
};
use target_vocabulary::NativeFunctionPublication;
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralTypeShape};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ByteSliceArrayAlias {
    pub(crate) operation: OperationId, // `EstablishScalarArray` operation that can alias `sequence`.
    pub(crate) sequence: PlaceId, // Immutable shared `@[u8]` place providing the backing bytes.
    pub(crate) base_offset: u32,  // Constant byte offset of element 0 within `sequence`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackedChunkSource {
    pub(crate) place: PlaceId,
    pub(crate) byte_offset: u32,
    pub(crate) deref_referent: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackedChunkArrayCopy {
    pub(crate) operation: OperationId,
    pub(crate) chunk_bytes: u32,
    pub(crate) chunk_count: u8,
    pub(crate) use_zmm_join: bool,
    pub(crate) chunks: [PackedChunkSource; 4],
}

pub(crate) struct PackedChunkCopyContext<'a> {
    pub(crate) source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    pub(crate) place_aliasing: &'a PlaceAliasingFacts,
    pub(crate) publication: Option<&'a NativeFunctionPublication>,
    pub(crate) vector_ssa: &'a super::super::vector_ssa::VectorSsaPlan,
    pub(crate) wide_features:
        Option<crate::instruction_selection::selection::scalar_graph::WideFeatures<'a>>,
    pub(crate) deployment_features: target::X86FeatureSet,
    pub(crate) target_env: target::NativeTarget,
    pub(crate) constraints: &'a selected_instructions::SelectedConstraintKeys,
    pub(crate) allow_vector128_copy: bool,
}

#[derive(Default)]
pub(crate) struct ByteSliceArrayAliasPlan {
    aliases: Vec<ByteSliceArrayAlias>, // Sorted by `operation` for binary search during selection.
    packed_chunk_copies: Vec<PackedChunkArrayCopy>, // Sorted by `operation` for binary search during selection.
    elidable_reads: Vec<OperationId>, // Sorted, deduped scalar/byte-slice read ops rendered dead when their array aliases or copies in packed chunks.
}

const IMMUTABLE_SEQ_INLINE_BITS: usize = 256;
const EMPTY_PLACE_RAW: u64 = 0;

// SplitMix64 finalizer to spread sequential `PlaceId` values across the power-of-two overflow table.
#[inline]
fn hash_place_raw(raw: u64) -> u64 {
    let mut mixed = raw;
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

#[derive(Default)]
struct ImmutableByteSeqSet {
    inline_words: [u64; 4], // Inline 256-bit bitset covering `PlaceId` values < 256 without heap allocation.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed table of raw `PlaceId` values >= 256 (`0` = empty).
    overflow_len: usize,
    non_empty: bool, // Tracks whether any ID was inserted so `is_empty()` is O(1) without scanning `inline_words`.
}

impl ImmutableByteSeqSet {
    fn is_empty(&self) -> bool {
        !self.non_empty
    }

    fn contains(&self, place: PlaceId) -> bool {
        let raw = place.get();
        if raw < IMMUTABLE_SEQ_INLINE_BITS as u64 {
            let bit_index = raw as usize;
            return (self.inline_words[bit_index >> 6] & (1u64 << (bit_index & 63))) != 0;
        }
        let Some(slots) = self.overflow_slots.as_deref() else {
            return false;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_place_raw(raw) as usize) & slot_mask;
        loop {
            let entry = slots[slot_position];
            if entry == EMPTY_PLACE_RAW {
                return false;
            }
            if entry == raw {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert(&mut self, place: PlaceId) -> bool {
        self.non_empty = true;
        let raw = place.get();
        if raw < IMMUTABLE_SEQ_INLINE_BITS as u64 {
            let bit_index = raw as usize;
            let word_index = bit_index >> 6;
            let bit_mask = 1u64 << (bit_index & 63);
            let prior = self.inline_words[word_index];
            if (prior & bit_mask) != 0 {
                return false;
            }
            self.inline_words[word_index] = prior | bit_mask;
            return true;
        }
        if self.contains(place) {
            return false;
        }
        let current_cap = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if (self.overflow_len + 1).saturating_mul(2) > current_cap {
            self.rehash_overflow(current_cap.saturating_mul(2).max(32));
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow slots initialized above");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_place_raw(raw) as usize) & slot_mask;
        while slots[slot_position] != EMPTY_PLACE_RAW {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = raw;
        self.overflow_len += 1;
        true
    }

    fn rehash_overflow(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_PLACE_RAW; slot_count];
        let slot_mask = slot_count - 1;
        if let Some(old_slots) = self.overflow_slots.as_deref() {
            for &entry_raw in old_slots {
                if entry_raw == EMPTY_PLACE_RAW {
                    continue;
                }
                let mut slot_position = (hash_place_raw(entry_raw) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_PLACE_RAW {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = entry_raw;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(slots));
    }
}

impl ByteSliceArrayAliasPlan {
    /// Identify immutable `[u8; N]` scalar arrays built from consecutive
    /// constant-offset `ByteSequenceRead` operations on an immutable shared
    /// byte sequence (`@[u8]` parameter or subslice thereof) in the same block.
    /// Such arrays can alias the sequence's backing memory directly instead of
    /// copying `N` bytes onto a fresh stack slot.
    pub(crate) fn analyze(
        function: &legalized_operations::native_geometry::NativeBody<'_>,
        place_aliasing: &PlaceAliasingFacts,
        publication: Option<&NativeFunctionPublication>,
    ) -> Self {
        let Some(structural) = function.structural.as_ref() else {
            return Self::default();
        };
        if function.blocks.first().is_some_and(|block| {
            let slab = block.instructions.slab();
            !slab.has_establish_scalar_array || !slab.has_byte_sequence_read
        }) {
            return Self::default();
        }

        // Collect places backed by an immutable shared `@[u8]` parameter first
        // (O(params)) so functions without shared byte slices bail immediately
        // without scanning `function.blocks`.
        let mut immutable_byte_seqs = ImmutableByteSeqSet::default();
        for param in structural.parameters.iter() {
            let is_shared_byte_slice = structural
                .structural_type(param.semantic.structural_type)
                .is_some_and(|decl| {
                    matches!(
                        decl.shape,
                        StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            } | terminal_psi::ByteSequenceCarrier::BoundedView {
                                access: Some(StructuralAccess::SharedBorrow),
                                ..
                            }
                        )
                    ) || (param.semantic.access == StructuralAccess::SharedBorrow
                        && matches!(
                            decl.shape,
                            StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed()
                        ))
                });
            if is_shared_byte_slice {
                immutable_byte_seqs.insert(param.semantic.place);
            }
        }
        if immutable_byte_seqs.is_empty() {
            return Self::default();
        }
        let Ok(u8_int) = ClosedIntegerType::new(IntegerSign::Unsigned, 8) else {
            return Self::default();
        };
        let u8_ty = ClosedScalarType::Integer(u8_int);

        // Single pass over instructions to detect candidate scalar arrays,
        // collect u64 constants, gather subslice/copy derivation edges, and
        // record any byte-sequence writes.
        let mut has_u8_array = false;
        let mut constants: Vec<(ValueId, u64)> = Vec::new();
        let mut derived_edges: Vec<(PlaceId, PlaceId)> = Vec::new();
        let mut written_byte_seqs: Vec<PlaceId> = Vec::new();
        for block in &function.blocks {
            for row in block.instructions.iter() {
                if let Some(const_value) = row.imm_u64() {
                    if let Some(result) = row.result {
                        constants.push((result.value, const_value));
                    }
                    continue;
                }
                let Some(kind) = row.structural() else {
                    continue;
                };
                match kind {
                    Kind::EstablishScalarArray {
                        elements, storage, ..
                    } if !elements.is_empty()
                        && storage.element() == u8_ty
                        && storage.shape().alignment == 1
                        && storage.shape().byte_size == elements.len() as u32 =>
                    {
                        has_u8_array = true;
                    }
                    Kind::Constant(IntegerValue::Unsigned(raw)) => {
                        if let Some(result) = row.result
                            && let Ok(const_value) = u64::try_from(*raw)
                        {
                            constants.push((result.value, const_value));
                        }
                    }
                    Kind::ByteSequenceSubslice {
                        result,
                        source,
                        indices,
                        ..
                    } if source.path.is_empty() && indices.is_empty() => {
                        derived_edges.push((source.place, result.place));
                    }
                    Kind::StructuralLeafCopy {
                        result,
                        source,
                        path:
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                                segments,
                            ),
                        byte_offset: 0,
                        indices,
                        ..
                    } if segments.is_empty() && indices.is_empty() => {
                        derived_edges.push((*source, result.place));
                    }
                    Kind::ByteSequenceWrite { destination, .. } => {
                        written_byte_seqs.push(destination.place);
                    }
                    Kind::InstallStaticInterrupt { .. }
                    | Kind::StaticInterrupt { .. }
                    | Kind::AccessLifecycle { .. }
                    | Kind::EstablishActivationClaim { .. }
                    | Kind::ReleaseActivationClaim { .. }
                    | Kind::SplitActivationClaim { .. }
                    | Kind::MergeActivationClaim { .. }
                    | Kind::CoreResidentStore { .. }
                    | Kind::CoreResidentLoad { .. }
                    | Kind::CoreResidentProject { .. }
                    | Kind::EstablishNativeCodeLayout { .. }
                    | Kind::ProgramImageAddress { .. }
                    | Kind::MachineAddress { .. }
                    | Kind::ObserveStorageLocation { .. }
                    | Kind::ActivateTaskRegister { .. }
                    | Kind::ReloadSegmentDescriptors { .. }
                    | Kind::ReadSegmentSelector { .. }
                    | Kind::ReadTaskRegister { .. }
                    | Kind::GlobalDescriptorTable { .. }
                    | Kind::FxState { .. }
                    | Kind::RegisterAccess { .. }
                    | Kind::PortWrite { .. }
                    | Kind::AccessorScalarAccess { .. }
                    | Kind::AtomicFence { .. }
                    | Kind::SelectMachine { .. }
                    | Kind::FloatResultPolicy { .. }
                    | Kind::AtomicAccess { .. }
                    | Kind::IeeeFloatCompare { .. }
                    | Kind::IeeeFloatClassify { .. }
                    | Kind::NearestIeeeFloatArithmetic { .. }
                    | Kind::EstablishByteSequenceConcatenation { .. }
                    | Kind::PackedIntegerUnary { .. }
                    | Kind::PackedIntegerBinary { .. }
                    | Kind::PackedFloatUnary { .. }
                    | Kind::PackedFloatBinary { .. }
                    | Kind::PackedIntegerTernary { .. }
                    | Kind::PackedFloatTernary { .. }
                    | Kind::EstablishStructuralArray { .. }
                    | Kind::EstablishScalarArray { .. }
                    | Kind::EstablishRecord { .. }
                    | Kind::EstablishZeroedStructural { .. }
                    | Kind::EstablishStructuralLocal { .. }
                    | Kind::EstablishCase { .. }
                    | Kind::EstablishAccessReference { .. }
                    | Kind::ElementViewFixedArray { .. }
                    | Kind::BorrowAt { .. }
                    | Kind::UpgradeMutability { .. }
                    | Kind::EstablishReference { .. }
                    | Kind::ReleaseReference { .. }
                    | Kind::EstablishPrimitiveLocal { .. }
                    | Kind::PrimitiveLocalStore { .. }
                    | Kind::PrimitiveScalarRead { .. }
                    | Kind::StructuralScalarFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldLength { .. }
                    | Kind::ByteSequenceStore { .. }
                    | Kind::StructuralByteSequenceFieldStore { .. }
                    | Kind::StructuralByteViewFieldStore { .. }
                    | Kind::StructuralByteSequenceFieldByteStore { .. }
                    | Kind::StructuralCaseMembership { .. }
                    | Kind::StructuralLeafCopy { .. }
                    | Kind::StoreStructuralField { .. }
                    | Kind::DecomposeStructuralValue { .. }
                    | Kind::EstablishTrivialAffineLocal { .. }
                    | Kind::WriteOnlyPrimitiveStore { .. }
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::AlphaConsoleReadByte { .. }
                    | Kind::AlphaConsoleWriteByte { .. }
                    | Kind::StructuralScalarFieldStore { .. }
                    | Kind::EstablishByteSequenceLiteral { .. }
                    | Kind::ByteSequenceSubslice { .. }
                    | Kind::ByteSequenceRead { .. }
                    | Kind::ByteSequenceLength { .. }
                    | Kind::ByteSequencePredicate { .. }
                    | Kind::ByteSequenceEqual { .. }
                    | Kind::EstablishElementView { .. }
                    | Kind::ElementViewWrite { .. }
                    | Kind::ElementViewSubslice { .. }
                    | Kind::ElementViewRead { .. }
                    | Kind::ElementViewLength { .. }
                    | Kind::Constant(_)
                    | Kind::BooleanNot { .. }
                    | Kind::IntegerWiden { .. }
                    | Kind::ScalarRepresentationView { .. }
                    | Kind::ScalarSelect { .. }
                    | Kind::ScalarClassify { .. }
                    | Kind::ScalarDeclassify { .. }
                    | Kind::IntegerExactCast { .. }
                    | Kind::Call(_)
                    | Kind::BoundarySettlement(_)
                    | Kind::NormalizedForeignCall(_)
                    | Kind::SaturatingBinary { .. }
                    | Kind::TrappingBinary { .. }
                    | Kind::TrappingConvert { .. }
                    | Kind::WrappingRemainder { .. }
                    | Kind::WrappingDivide { .. }
                    | Kind::WrappingAdd { .. }
                    | Kind::WrappingSubtract { .. }
                    | Kind::WrappingMultiply { .. }
                    | Kind::WrappingShiftLeft { .. }
                    | Kind::WrappingShiftRight { .. }
                    | Kind::ExactShiftLeft { .. }
                    | Kind::ExactShiftRight { .. }
                    | Kind::ExactBinary { .. }
                    | Kind::BitwiseAnd { .. }
                    | Kind::BitwiseOr { .. }
                    | Kind::BitwiseXor { .. }
                    | Kind::BitwiseNot { .. }
                    | Kind::BitOp { .. }
                    | Kind::WideIntegerConstant { .. }
                    | Kind::Compare { .. } => {}
                }
            }
        }
        if !has_u8_array || constants.is_empty() {
            return Self::default();
        }
        if !constants.is_sorted_by_key(|(entry_value, _)| *entry_value) {
            constants.sort_unstable_by_key(|(entry_value, _)| *entry_value);
        }

        if !derived_edges.is_empty() {
            loop {
                let mut added = false;
                for &(src_place, dst_place) in &derived_edges {
                    if immutable_byte_seqs.contains(src_place)
                        && immutable_byte_seqs.insert(dst_place)
                    {
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
        }
        // Fail closed if any instruction writes through a tracked byte sequence.
        if written_byte_seqs
            .iter()
            .any(|&place| immutable_byte_seqs.contains(place))
        {
            return Self::default();
        }

        let mut aliases = Vec::new();
        let mut elidable_reads = Vec::new();
        // Reads in the current block: (result ValueId, read op, seq place, const byte offset).
        let mut block_reads: Vec<(ValueId, OperationId, PlaceId, u64)> = Vec::new();
        let mut read_ops: Vec<OperationId> = Vec::new();
        for block in &function.blocks {
            block_reads.clear();
            let mut block_reads_sorted = true;
            for row in block.instructions.iter() {
                let Some(kind) = row.structural() else {
                    continue;
                };
                match kind {
                    Kind::ByteSequenceRead {
                        source,
                        indices,
                        index,
                        length,
                        ..
                    } => {
                        if let Some(result) = row.result
                            && result.scalar_type == u8_ty
                            && row.ownership.is_empty()
                            && source.path.is_empty()
                            && indices.is_empty()
                            && immutable_byte_seqs.contains(source.place)
                            && !function
                                .parameters
                                .iter()
                                .any(|parameter| parameter.value == *length)
                            && let Ok(slot) = constants
                                .binary_search_by_key(index, |(entry_value, _)| *entry_value)
                        {
                            if let Some(&(last_value, ..)) = block_reads.last()
                                && last_value > result.value
                            {
                                block_reads_sorted = false;
                            }
                            block_reads.push((
                                result.value,
                                row.operation,
                                source.place,
                                constants[slot].1,
                            ));
                        }
                    }
                    Kind::EstablishScalarArray {
                        result,
                        elements,
                        storage,
                    } => {
                        if elements.is_empty()
                            || row.result.is_some()
                            || !row.ownership.is_empty()
                            || result.multiplicity != StructuralMultiplicity::Unrestricted
                            || !result.claims.is_empty()
                            || !result.qualification_establishments.is_empty()
                            || storage.element() != u8_ty
                            || storage.shape().byte_size != elements.len() as u32
                            || storage.shape().alignment != 1
                            || block_reads.len() < elements.len()
                            || !place_aliasing.is_immutable_result(result.place)
                            || publication
                                .is_some_and(|pub_fn| pub_fn.byte_literal(row.operation).is_some())
                        {
                            continue;
                        }
                        if !block_reads_sorted {
                            block_reads.sort_unstable_by_key(|(entry_value, ..)| *entry_value);
                            block_reads_sorted = true;
                        }
                        let mut matched_seq: Option<PlaceId> = None;
                        let mut base_offset: Option<u32> = None;
                        read_ops.clear();
                        let mut ok = true;
                        for (ordinal, element) in elements.iter().enumerate() {
                            let Ok(read_position) = block_reads
                                .binary_search_by_key(element, |(entry_value, ..)| *entry_value)
                            else {
                                ok = false;
                                break;
                            };
                            let (_, read_op, seq, offset) = block_reads[read_position];
                            match (matched_seq, base_offset) {
                                (None, None) => {
                                    let Ok(base) = u32::try_from(offset) else {
                                        ok = false;
                                        break;
                                    };
                                    matched_seq = Some(seq);
                                    base_offset = Some(base);
                                }
                                (Some(prev_seq), Some(base)) => {
                                    if seq != prev_seq
                                        || u64::from(base).checked_add(ordinal as u64)
                                            != Some(offset)
                                    {
                                        ok = false;
                                        break;
                                    }
                                }
                                _ => unreachable!(),
                            }
                            read_ops.push(read_op);
                        }
                        if ok
                            && let (Some(sequence), Some(base_offset)) = (matched_seq, base_offset)
                        {
                            aliases.push(ByteSliceArrayAlias {
                                operation: row.operation,
                                sequence,
                                base_offset,
                            });
                            elidable_reads.extend_from_slice(&read_ops);
                        }
                    }
                    Kind::InstallStaticInterrupt { .. }
                    | Kind::StaticInterrupt { .. }
                    | Kind::AccessLifecycle { .. }
                    | Kind::EstablishActivationClaim { .. }
                    | Kind::ReleaseActivationClaim { .. }
                    | Kind::SplitActivationClaim { .. }
                    | Kind::MergeActivationClaim { .. }
                    | Kind::CoreResidentStore { .. }
                    | Kind::CoreResidentLoad { .. }
                    | Kind::CoreResidentProject { .. }
                    | Kind::EstablishNativeCodeLayout { .. }
                    | Kind::ProgramImageAddress { .. }
                    | Kind::MachineAddress { .. }
                    | Kind::ObserveStorageLocation { .. }
                    | Kind::ActivateTaskRegister { .. }
                    | Kind::ReloadSegmentDescriptors { .. }
                    | Kind::ReadSegmentSelector { .. }
                    | Kind::ReadTaskRegister { .. }
                    | Kind::GlobalDescriptorTable { .. }
                    | Kind::FxState { .. }
                    | Kind::RegisterAccess { .. }
                    | Kind::PortWrite { .. }
                    | Kind::AccessorScalarAccess { .. }
                    | Kind::AtomicFence { .. }
                    | Kind::SelectMachine { .. }
                    | Kind::FloatResultPolicy { .. }
                    | Kind::AtomicAccess { .. }
                    | Kind::IeeeFloatCompare { .. }
                    | Kind::IeeeFloatClassify { .. }
                    | Kind::NearestIeeeFloatArithmetic { .. }
                    | Kind::EstablishByteSequenceConcatenation { .. }
                    | Kind::PackedIntegerUnary { .. }
                    | Kind::PackedIntegerBinary { .. }
                    | Kind::PackedFloatUnary { .. }
                    | Kind::PackedFloatBinary { .. }
                    | Kind::PackedIntegerTernary { .. }
                    | Kind::PackedFloatTernary { .. }
                    | Kind::EstablishStructuralArray { .. }
                    | Kind::EstablishRecord { .. }
                    | Kind::EstablishZeroedStructural { .. }
                    | Kind::EstablishStructuralLocal { .. }
                    | Kind::EstablishCase { .. }
                    | Kind::EstablishAccessReference { .. }
                    | Kind::ElementViewFixedArray { .. }
                    | Kind::BorrowAt { .. }
                    | Kind::UpgradeMutability { .. }
                    | Kind::EstablishReference { .. }
                    | Kind::ReleaseReference { .. }
                    | Kind::EstablishPrimitiveLocal { .. }
                    | Kind::PrimitiveLocalStore { .. }
                    | Kind::PrimitiveScalarRead { .. }
                    | Kind::StructuralScalarFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldLength { .. }
                    | Kind::ByteSequenceStore { .. }
                    | Kind::StructuralByteSequenceFieldStore { .. }
                    | Kind::StructuralByteViewFieldStore { .. }
                    | Kind::StructuralByteSequenceFieldByteStore { .. }
                    | Kind::StructuralCaseMembership { .. }
                    | Kind::StructuralLeafCopy { .. }
                    | Kind::StoreStructuralField { .. }
                    | Kind::DecomposeStructuralValue { .. }
                    | Kind::EstablishTrivialAffineLocal { .. }
                    | Kind::WriteOnlyPrimitiveStore { .. }
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::AlphaConsoleReadByte { .. }
                    | Kind::AlphaConsoleWriteByte { .. }
                    | Kind::StructuralScalarFieldStore { .. }
                    | Kind::EstablishByteSequenceLiteral { .. }
                    | Kind::ByteSequenceSubslice { .. }
                    | Kind::ByteSequenceWrite { .. }
                    | Kind::ByteSequenceLength { .. }
                    | Kind::ByteSequencePredicate { .. }
                    | Kind::ByteSequenceEqual { .. }
                    | Kind::EstablishElementView { .. }
                    | Kind::ElementViewWrite { .. }
                    | Kind::ElementViewSubslice { .. }
                    | Kind::ElementViewRead { .. }
                    | Kind::ElementViewLength { .. }
                    | Kind::Constant(_)
                    | Kind::BooleanNot { .. }
                    | Kind::IntegerWiden { .. }
                    | Kind::ScalarRepresentationView { .. }
                    | Kind::ScalarSelect { .. }
                    | Kind::ScalarClassify { .. }
                    | Kind::ScalarDeclassify { .. }
                    | Kind::IntegerExactCast { .. }
                    | Kind::Call(_)
                    | Kind::BoundarySettlement(_)
                    | Kind::NormalizedForeignCall(_)
                    | Kind::SaturatingBinary { .. }
                    | Kind::TrappingBinary { .. }
                    | Kind::TrappingConvert { .. }
                    | Kind::WrappingRemainder { .. }
                    | Kind::WrappingDivide { .. }
                    | Kind::WrappingAdd { .. }
                    | Kind::WrappingSubtract { .. }
                    | Kind::WrappingMultiply { .. }
                    | Kind::WrappingShiftLeft { .. }
                    | Kind::WrappingShiftRight { .. }
                    | Kind::ExactShiftLeft { .. }
                    | Kind::ExactShiftRight { .. }
                    | Kind::ExactBinary { .. }
                    | Kind::BitwiseAnd { .. }
                    | Kind::BitwiseOr { .. }
                    | Kind::BitwiseXor { .. }
                    | Kind::BitwiseNot { .. }
                    | Kind::BitOp { .. }
                    | Kind::WideIntegerConstant { .. }
                    | Kind::Compare { .. } => {}
                }
            }
        }
        if !aliases.is_sorted_by_key(|alias_entry| alias_entry.operation) {
            aliases.sort_unstable_by_key(|alias_entry| alias_entry.operation);
        }
        if !elidable_reads.is_sorted() {
            elidable_reads.sort_unstable();
        }
        elidable_reads.dedup();
        Self {
            aliases,
            packed_chunk_copies: Vec::new(),
            elidable_reads,
        }
    }

    /// Identify 16-, 32-, or 64-byte `EstablishScalarArray` operations built
    /// purely from contiguous constant-offset `StructuralScalarFieldRead` /
    /// `PrimitiveScalarRead` chunks in the same block (such as SIMD `low`,
    /// `high`, and `from_halves` constructors) so selection emits packed chunk
    /// transfers directly and elides the dead scalar lane reads.
    pub(crate) fn analyze_packed_chunk_copies(&mut self, ctx: PackedChunkCopyContext<'_>) {
        if ctx.source.structural.is_none() || !ctx.allow_vector128_copy {
            return;
        }
        if ctx.source.blocks.first().is_some_and(|block| {
            let slab = block.instructions.slab();
            !slab.has_establish_scalar_array || !slab.has_scalar_field_read
        }) {
            return;
        }
        let arch = ctx.target_env.architecture;
        let has_128 = matches!(
            arch,
            target::Architecture::X86_64 | target::Architecture::Aarch64
        ) && ctx.constraints.packed_load_128.is_some()
            && ctx.constraints.packed_store_128.is_some();
        let has_256 = arch == target::Architecture::X86_64
            && ctx.constraints.packed_load_256.is_some()
            && ctx.constraints.packed_store_256.is_some();
        let has_512_join = has_256
            && ctx.constraints.packed_store_512.is_some()
            && ctx.constraints.packed_insert_high_256_of_512_reg.is_some();
        if !has_128 && !has_256 {
            return;
        }

        #[derive(Clone, Copy)]
        struct BlockScalarRead {
            value: ValueId,
            operation: OperationId,
            place: PlaceId,
            byte_offset: u32,
            byte_width: u8,
            scalar_type: ClosedScalarType,
            deref_referent: bool,
        }

        let base_features = ctx.deployment_features.with_implied();
        let mut block_reads: Vec<BlockScalarRead> = Vec::new();
        let mut matched: Vec<BlockScalarRead> = Vec::new();
        let mut added_elidable = false;

        for (block_index, block) in ctx.source.blocks.iter().enumerate() {
            block_reads.clear();
            let block_features = ctx
                .wide_features
                .map_or(base_features, |wf| wf.at(block_index))
                .with_implied();
            let block_has_256 = has_256 && block_features.contains(target::X86TargetFeature::Avx2);
            let block_has_512_join =
                has_512_join && block_features.contains(target::X86TargetFeature::Avx512f);

            for row in block.instructions.iter() {
                let Some(kind) = row.structural() else {
                    continue;
                };
                if let Kind::StructuralScalarFieldRead { .. } | Kind::PrimitiveScalarRead { .. } =
                    kind
                {
                    let indices_empty = if let Kind::PrimitiveScalarRead { indices, .. } = kind {
                        indices.is_empty()
                    } else {
                        true
                    };
                    if !indices_empty || !row.ownership.is_empty() {
                        continue;
                    }
                    let Some(def) = row.result else {
                        continue;
                    };
                    let Some((read_place, byte_offset, pointer_slots)) =
                        crate::instruction_selection::selection::primitive_local_input::read_geometry(
                            ctx.source, row,
                        )
                    else {
                        continue;
                    };
                    if !pointer_slots.is_empty() {
                        continue;
                    }
                    if ctx.vector_ssa.spec(read_place).is_none()
                        && ctx.place_aliasing.is_fragment_eligible(read_place)
                        && !crate::instruction_selection::selection::reference_input::root_type(
                            ctx.source, read_place,
                        )
                        .and_then(|root_ty| ctx.source.geometry().shape(root_ty).ok())
                        .is_some_and(|shape| shape.byte_size > 16)
                    {
                        continue;
                    }
                    if ctx.vector_ssa.spec(read_place).is_none()
                        && crate::instruction_selection::selection::reference_input::uniform_block_parameter_scalar_codec(
                            ctx.source,
                            read_place,
                        )
                        .is_some()
                    {
                        continue;
                    }
                    let Some(codec) =
                        crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
                            ctx.source, row,
                        )
                    else {
                        continue;
                    };
                    let Some(canonical) =
                        runtime_abi::ScalarStorageCodec::from_scalar(def.scalar_type.as_checking())
                    else {
                        continue;
                    };
                    if codec != canonical || !matches!(codec.byte_size(), 1 | 2 | 4 | 8) {
                        continue;
                    }
                    let byte_width = codec.byte_size();
                    let deref_referent = matches!(
                        kind,
                        Kind::StructuralScalarFieldRead { source, .. }
                            if matches!(
                                source.path.first(),
                                Some(terminal_psi::StructuralPathSegment::Referent)
                            )
                    );
                    block_reads.push(BlockScalarRead {
                        value: def.value,
                        operation: row.operation,
                        place: read_place,
                        byte_offset,
                        byte_width,
                        scalar_type: def.scalar_type,
                        deref_referent,
                    });
                    continue;
                }

                if let Kind::EstablishScalarArray {
                    result,
                    elements,
                    storage,
                } = kind
                {
                    let total_bytes = storage.shape().byte_size;
                    let dest_spec = ctx.vector_ssa.spec(result.place);
                    // A memory destination can accept the whole array. Vector SSA
                    // destinations must also agree with the planned chunk layout.
                    let destination_width = match dest_spec {
                        Some(spec)
                            if spec.total_bytes == total_bytes
                                && matches!(spec.chunk_bytes, 16 | 32 | 64) =>
                        {
                            spec.chunk_bytes
                        }
                        Some(_) => continue,
                        None => total_bytes,
                    };
                    if !block_reads.is_empty()
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && ctx
                            .publication
                            .and_then(|pub_fn| pub_fn.byte_literal(row.operation))
                            .is_none()
                        && self.alias(row.operation).is_none()
                        && matches!(total_bytes, 16 | 32 | 64)
                        && elements.len() >= 2
                        && let Some((0, lane_width)) = storage.element_offset(0)
                        && matches!(lane_width, 1 | 2 | 4 | 8)
                        && u32::try_from(elements.len())
                            .ok()
                            .and_then(|count| count.checked_mul(u32::from(lane_width)))
                            == Some(total_bytes)
                        && runtime_abi::ScalarStorageCodec::from_scalar(
                            storage.element().as_checking(),
                        )
                        .is_some_and(|codec| codec.byte_size() == lane_width)
                        && (0..elements.len()).all(|ordinal| {
                            storage.element_offset(ordinal)
                                == Some(((ordinal as u32) * u32::from(lane_width), lane_width))
                        })
                    {
                        matched.clear();
                        let mut all_found = true;
                        for &element in elements.iter() {
                            if let Some(&read) = block_reads
                                .iter()
                                .rev()
                                .find(|entry| entry.value == element)
                                && read.scalar_type == storage.element()
                                && read.byte_width == lane_width
                                && read.place != result.place
                            {
                                matched.push(read);
                            } else {
                                all_found = false;
                                break;
                            }
                        }
                        if all_found {
                            let mut candidate_widths = [0u32; 2];
                            let mut candidate_len = 0usize;
                            if let Some(spec) = dest_spec {
                                match spec.chunk_bytes {
                                    64 if total_bytes == 64
                                        && block_has_256
                                        && block_has_512_join =>
                                    {
                                        candidate_widths[0] = 32;
                                        candidate_len = 1;
                                    }
                                    32 if block_has_256 && total_bytes >= 32 => {
                                        candidate_widths[0] = 32;
                                        candidate_len = 1;
                                    }
                                    16 if has_128 => {
                                        candidate_widths[0] = 16;
                                        candidate_len = 1;
                                    }
                                    _ => {}
                                }
                            } else {
                                if block_has_256 && total_bytes >= 32 {
                                    candidate_widths[candidate_len] = 32;
                                    candidate_len += 1;
                                }
                                if has_128 {
                                    candidate_widths[candidate_len] = 16;
                                    candidate_len += 1;
                                }
                            }
                            for &chunk_bytes in &candidate_widths[..candidate_len] {
                                let chunk_count = (total_bytes / chunk_bytes) as usize;
                                let elems_per_chunk =
                                    (chunk_bytes / u32::from(lane_width)) as usize;
                                if chunk_count == 0
                                    || chunk_count > 4
                                    || chunk_count * elems_per_chunk != matched.len()
                                {
                                    continue;
                                }
                                let mut chunks = [PackedChunkSource {
                                    place: result.place,
                                    byte_offset: 0,
                                    deref_referent: false,
                                }; 4];
                                let mut valid = true;
                                for (chunk_idx, slot) in
                                    chunks.iter_mut().take(chunk_count).enumerate()
                                {
                                    let slice = &matched[chunk_idx * elems_per_chunk
                                        ..(chunk_idx + 1) * elems_per_chunk];
                                    let first = slice[0];
                                    if !slice.iter().enumerate().all(|(lane, read)| {
                                        read.place == first.place
                                            && read.deref_referent == first.deref_referent
                                            && first
                                                .byte_offset
                                                .checked_add((lane as u32) * u32::from(lane_width))
                                                == Some(read.byte_offset)
                                    }) {
                                        valid = false;
                                        break;
                                    }
                                    if !first.deref_referent
                                        && let Some(src_spec) = ctx.vector_ssa.spec(first.place)
                                        && (src_spec.chunk_bytes != chunk_bytes
                                            || !first
                                                .byte_offset
                                                .is_multiple_of(src_spec.chunk_bytes)
                                            || first.byte_offset >= src_spec.total_bytes)
                                    {
                                        valid = false;
                                        break;
                                    }
                                    *slot = PackedChunkSource {
                                        place: first.place,
                                        byte_offset: first.byte_offset,
                                        deref_referent: first.deref_referent,
                                    };
                                }
                                if valid {
                                    let use_zmm_join = total_bytes == 64
                                        && chunk_bytes == 32
                                        && chunk_count == 2
                                        && block_has_512_join
                                        && destination_width == 64;
                                    self.packed_chunk_copies.push(PackedChunkArrayCopy {
                                        operation: row.operation,
                                        chunk_bytes,
                                        chunk_count: chunk_count as u8,
                                        use_zmm_join,
                                        chunks,
                                    });
                                    self.elidable_reads
                                        .extend(matched.iter().map(|read| read.operation));
                                    added_elidable = true;
                                    break;
                                }
                            }
                        }
                    }
                    continue;
                }

                if !instruction_preserves_scalar_reads(kind) {
                    block_reads.clear();
                }
            }
        }

        if !self
            .packed_chunk_copies
            .is_sorted_by_key(|copy| copy.operation)
        {
            self.packed_chunk_copies
                .sort_unstable_by_key(|copy| copy.operation);
        }
        if added_elidable {
            self.elidable_reads.sort_unstable();
            self.elidable_reads.dedup();
        }
    }

    #[inline]
    pub(crate) fn alias(&self, operation: OperationId) -> Option<ByteSliceArrayAlias> {
        self.aliases
            .binary_search_by_key(&operation, |alias_entry| alias_entry.operation)
            .ok()
            .map(|alias_index| self.aliases[alias_index])
    }

    #[inline]
    pub(crate) fn packed_chunk_copy(&self, operation: OperationId) -> Option<PackedChunkArrayCopy> {
        self.packed_chunk_copies
            .binary_search_by_key(&operation, |copy| copy.operation)
            .ok()
            .map(|copy_index| self.packed_chunk_copies[copy_index])
    }

    #[inline]
    pub(crate) fn is_aliased_array(&self, operation: OperationId) -> bool {
        self.aliases
            .binary_search_by_key(&operation, |alias_entry| alias_entry.operation)
            .is_ok()
            || self
                .packed_chunk_copies
                .binary_search_by_key(&operation, |copy| copy.operation)
                .is_ok()
    }

    #[inline]
    pub(crate) fn is_elidable_read(&self, operation: OperationId) -> bool {
        self.elidable_reads.binary_search(&operation).is_ok()
    }
}

/// Fail-closed predicate for instructions that cannot mutate any existing
/// in-block scalar read source place.
fn instruction_preserves_scalar_reads(kind: &Kind) -> bool {
    match kind {
        Kind::EstablishRecord { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::BorrowAt { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishElementView { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ElementViewLength { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ReleaseReference { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::Constant(_)
        | Kind::WideIntegerConstant { .. }
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::ScalarSelect { .. }
        | Kind::ScalarClassify { .. }
        | Kind::ScalarDeclassify { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => true,
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::AtomicAccess { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::Call(_)
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_) => false,
    }
}

fn load_packed_chunk_array_copy_chunks(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    copy: PackedChunkArrayCopy,
    prov_slot: &mut Option<selected_instructions::SelectedInstructionProvenance>,
) -> Result<[selected_instructions::VirtualRegisterId; 4], SelectedInstructionError> {
    let origin = selected_instructions::SelectedMemoryAccessOrigin::Operation(row.operation);
    let (load_key, width_bits) = match copy.chunk_bytes {
        16 => (
            builder
                .constraints
                .packed_load_128
                .ok_or_else(SelectedInstructionError::custody)?,
            128u16,
        ),
        32 => (
            builder
                .constraints
                .packed_load_256
                .ok_or_else(SelectedInstructionError::custody)?,
            256u16,
        ),
        _ => return Err(SelectedInstructionError::custody()),
    };
    let count = usize::from(copy.chunk_count);
    let mut chunk_regs = [selected_instructions::VirtualRegisterId(0); 4];
    for (chunk_index, chunk) in copy.chunks.iter().take(count).enumerate() {
        if !chunk.deref_referent
            && let Some(reg) = builder.transport.packed_vector_chunk(
                chunk.place,
                chunk.byte_offset,
                copy.chunk_bytes,
            )
        {
            chunk_regs[chunk_index] = reg;
            continue;
        }
        let prov = prov_slot
            .get_or_insert_with(|| super::super::provenance_for(builder, row))
            .clone();
        let empty_slots: [target_vocabulary::TargetCasePointerSlot; 0] = [];
        let (base_opt, _) = super::super::runtime_address::projection_origin(
            source,
            builder,
            row,
            chunk.place,
            chunk.byte_offset,
            &empty_slots,
        )?;
        let base_pointer = base_opt.ok_or_else(SelectedInstructionError::custody)?;
        let source_pointer = if chunk.deref_referent {
            super::super::reference::load(builder, row, chunk.place, base_pointer)?
        } else {
            base_pointer
        };
        let (input, displacement) = if super::super::admits_memory_displacement(
            builder,
            chunk.byte_offset,
            copy.chunk_bytes,
        ) {
            (source_pointer, chunk.byte_offset)
        } else {
            super::super::displaced_memory_pointer(
                builder,
                chunk.place,
                source_pointer,
                chunk.byte_offset,
                copy.chunk_bytes,
                prov.clone(),
            )?
        };
        let value =
            super::super::vector_ssa::alloc_vector_register(builder, load_key, 1, width_bits)?;
        super::super::runtime_address::footprint_at_origin(
            builder,
            origin,
            chunk.place,
            chunk.byte_offset,
            copy.chunk_bytes,
            &[],
            super::super::runtime_address::Written::None,
        )?;
        let load_kind = match copy.chunk_bytes {
            16 => selected_instructions::SelectedInstructionKind::PackedLoad128 {
                byte_offset: displacement,
            },
            32 => selected_instructions::SelectedInstructionKind::PackedLoad256 {
                byte_offset: displacement,
            },
            _ => return Err(SelectedInstructionError::custody()),
        };
        builder.emit(load_kind, load_key, &[input, value], prov)?;
        chunk_regs[chunk_index] = value;
    }
    Ok(chunk_regs)
}

fn emit_packed_chunk_array_copy_into_vector_ssa(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    dest_place: PlaceId,
    vec_spec: super::super::vector_ssa::VectorSsaSpec,
    copy: PackedChunkArrayCopy,
) -> Result<(), SelectedInstructionError> {
    let mut prov_slot = None;
    let chunk_regs =
        load_packed_chunk_array_copy_chunks(source, row, builder, copy, &mut prov_slot)?;
    let count = usize::from(copy.chunk_count);
    if copy.use_zmm_join {
        if vec_spec.chunk_bytes != 64 || count != 2 {
            return Err(SelectedInstructionError::custody());
        }
        let prov = prov_slot
            .get_or_insert_with(|| super::super::provenance_for(builder, row))
            .clone();
        let insert_key = builder
            .constraints
            .packed_insert_high_256_of_512_reg
            .ok_or_else(SelectedInstructionError::custody)?;
        let wide = super::super::vector_ssa::alloc_vector_register(builder, insert_key, 2, 512)?;
        builder.emit(
            selected_instructions::SelectedInstructionKind::PackedInsertHigh256Of512Reg,
            insert_key,
            &[chunk_regs[0], chunk_regs[1], wide],
            prov,
        )?;
        builder
            .transport
            .push_packed_vector(dest_place, 0, 64, wide);
        return Ok(());
    }
    if vec_spec.chunk_bytes != copy.chunk_bytes || count != vec_spec.chunk_count() {
        return Err(SelectedInstructionError::custody());
    }
    for (chunk_index, &chunk_reg) in chunk_regs.iter().take(count).enumerate() {
        let cursor = (chunk_index as u32) * copy.chunk_bytes;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, copy.chunk_bytes, chunk_reg);
    }
    if prov_slot.is_none() {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().copied());
    }
    Ok(())
}

fn emit_packed_chunk_array_copy(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    slot: selected_instructions::LocalStorageSlotId,
    dest_place: PlaceId,
    dest_pointer: selected_instructions::VirtualRegisterId,
    copy: PackedChunkArrayCopy,
) -> Result<(), SelectedInstructionError> {
    let origin = selected_instructions::SelectedMemoryAccessOrigin::Operation(row.operation);
    let mut prov_slot = None;
    let chunk_regs =
        load_packed_chunk_array_copy_chunks(source, row, builder, copy, &mut prov_slot)?;
    let prov = prov_slot.unwrap_or_else(|| super::super::provenance_for(builder, row));
    let count = usize::from(copy.chunk_count);

    if copy.use_zmm_join {
        let insert_key = builder
            .constraints
            .packed_insert_high_256_of_512_reg
            .ok_or_else(SelectedInstructionError::custody)?;
        let store_key = builder
            .constraints
            .packed_store_512
            .ok_or_else(SelectedInstructionError::custody)?;
        let wide = super::super::vector_ssa::alloc_vector_register(builder, insert_key, 2, 512)?;
        builder.emit(
            selected_instructions::SelectedInstructionKind::PackedInsertHigh256Of512Reg,
            insert_key,
            &[chunk_regs[0], chunk_regs[1], wide],
            prov.clone(),
        )?;
        super::super::memory_at_origin(
            builder,
            origin,
            dest_place,
            0,
            64,
            selected_instructions::SelectedMemoryAccessRole::WriteLocal { slot },
        )?;
        builder.emit(
            selected_instructions::SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
            store_key,
            &[dest_pointer, wide],
            prov,
        )?;
        return Ok(());
    }

    let store_key = match copy.chunk_bytes {
        16 => builder
            .constraints
            .packed_store_128
            .ok_or_else(SelectedInstructionError::custody)?,
        32 => builder
            .constraints
            .packed_store_256
            .ok_or_else(SelectedInstructionError::custody)?,
        _ => return Err(SelectedInstructionError::custody()),
    };
    for (chunk_index, &chunk_reg) in chunk_regs.iter().take(count).enumerate() {
        let destination_offset = (chunk_index as u32) * copy.chunk_bytes;
        let (output, displacement) = if super::super::admits_memory_displacement(
            builder,
            destination_offset,
            copy.chunk_bytes,
        ) {
            (dest_pointer, destination_offset)
        } else {
            super::super::displaced_memory_pointer(
                builder,
                dest_place,
                dest_pointer,
                destination_offset,
                copy.chunk_bytes,
                prov.clone(),
            )?
        };
        super::super::memory_at_origin(
            builder,
            origin,
            dest_place,
            destination_offset,
            copy.chunk_bytes,
            selected_instructions::SelectedMemoryAccessRole::WriteLocal { slot },
        )?;
        let store_kind = match copy.chunk_bytes {
            16 => selected_instructions::SelectedInstructionKind::PackedStore128 {
                byte_offset: displacement,
            },
            32 => selected_instructions::SelectedInstructionKind::PackedStore256 {
                byte_offset: displacement,
            },
            _ => return Err(SelectedInstructionError::custody()),
        };
        builder.emit(store_kind, store_key, &[output, chunk_reg], prov.clone())?;
    }
    Ok(())
}

/// Only dense, native-width integer elements can use their existing GPRs
/// directly as fragments. A projected read must select one complete lane.
pub(super) fn fragment_width(storage: ScalarArrayStorage) -> Option<u32> {
    let ClosedScalarType::Integer(integer) = storage.element() else {
        return None;
    };
    let (0, width @ (1 | 2 | 4 | 8)) = storage.element_offset(0)? else {
        return None;
    };
    (storage.shape().byte_size <= 64
        && !integer.is_address()
        && integer.bits() == u16::from(width) * 8)
        .then_some(u32::from(width))
}

fn establish_in_fragments(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    established: &terminal_psi::StructuralOperationResult,
    storage: ScalarArrayStorage,
    elements: &[ValueId],
) -> Result<bool, SelectedInstructionError> {
    let Some(width) = fragment_width(storage) else {
        return Ok(false);
    };
    let place = established.place;
    let byte_size = storage.shape().byte_size;
    let transport = &builder.transport;
    let non_escaping = |candidate| {
        let facts = transport.place_facts;
        let index = facts.partition_point(|fact| fact.place < candidate);
        facts.get(index).is_some_and(|fact| {
            fact.place == candidate
                && fact.structural_type == established.structural_type
                && fact.byte_size == byte_size
                && !fact.escapes_address
        }) && !matches!(facts.get(index + 1), Some(next) if next.place == candidate)
    };
    if !transport.place_facts_sorted
        || !non_escaping(place)
        || !row.ownership.is_empty()
        || !transport.place_aliasing.is_immutable_result(place)
        || transport.vector_ssa.spec(place).is_some()
        || transport.byte_slice_aliases.is_aliased_array(row.operation)
        || u32::try_from(elements.len())
            .ok()
            .and_then(|count| count.checked_mul(width))
            != Some(byte_size)
        || !transport.place_aliasing.has_only_local_consumers(
            source,
            row.operation,
            place,
            |read, target| {
                // A packed chunk copy can subsume a scalar read and still need
                // the source pointer. Leave that plan and its storage intact.
                !transport
                    .byte_slice_aliases
                    .is_elidable_read(read.operation)
                    && (target == place || non_escaping(target))
                    && super::place_aliasing::direct_fragment_scalar_read_geometry(source, read)
                        .is_some_and(|(read_place, offset, size)| {
                            read_place == target
                                && size == width
                                && offset.is_multiple_of(width)
                                && offset < byte_size
                        })
            },
        )
    {
        return Ok(false);
    }
    for (ordinal, &element) in elements.iter().enumerate() {
        let byte_offset = storage
            .element_byte_offset(ordinal)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (_, register, _, actual) = builder
            .resolve(element)
            .ok_or_else(SelectedInstructionError::custody)?;
        if actual != storage.element()
            || builder.registers[register.0 as usize].class != builder.class
        {
            return Err(SelectedInstructionError::custody());
        }
        builder
            .transport
            .fragments
            .push(super::super::TransportFragment {
                place,
                byte_offset,
                byte_size: width,
                register,
            });
    }
    builder
        .pending_provenance
        .extend_operations([row.operation]);
    builder
        .pending_provenance
        .extend_values(elements.iter().copied());
    builder
        .pending_provenance
        .extend_work(row.work.iter().copied());
    Ok(true)
}

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, storage, elements) =
        crate::instruction_selection::selection::scalar_array_input::storage(
            source,
            Some(row.payload()),
            row.result,
        )
        .ok_or_else(|| SelectedInstructionError::custody())?;
    let shape = storage.shape();
    if let Some(literal) = builder
        .publication
        .and_then(|publication| publication.byte_literal(row.operation))
    {
        let byte_size =
            usize::try_from(shape.byte_size).map_err(|_| SelectedInstructionError::custody())?;
        if literal.place != established.place
            || literal.bytes.len() != byte_size
            || usize::from(literal.alignment) < usize::from(shape.alignment)
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = super::super::transport_register(builder, established.place, 0)?;
        let key = builder
            .constraints
            .byte_literal_image_address
            .ok_or_else(SelectedInstructionError::custody)?;
        let address_prov = super::super::provenance_for(builder, row);
        builder.emit_image(
            selected_instructions::SelectedImageAddressReference::ByteLiteral {
                operation: row.operation,
                place: established.place,
            },
            key,
            &[pointer],
            address_prov,
        )?;
        builder
            .transport
            .pointers
            .push((established.place, pointer));
        return Ok(());
    }
    if let Some(alias) = builder.transport.byte_slice_aliases.alias(row.operation)
        && super::super::views_and_bytes::byte_views::unsliced_payload_offset(
            source,
            alias.sequence,
        ) == 0
    {
        let backing = super::super::views_and_bytes::byte_views::backing_pointer(
            source,
            builder,
            row,
            alias.sequence,
        )?;
        let base_pointer = if let Some(view) = builder.transport.view(alias.sequence).copied() {
            let pointer = super::super::transport_register(builder, established.place, 0)?;
            let address_prov = super::super::provenance_for(builder, row);
            builder.emit_byte_view_address(backing, view.byte_offset, pointer, address_prov)?;
            pointer
        } else {
            if alias.base_offset == 0 {
                builder
                    .pending_provenance
                    .extend_operations([row.operation]);
                builder
                    .pending_provenance
                    .extend_work(row.work.iter().copied());
            }
            backing
        };
        let pointer = if alias.base_offset == 0 {
            base_pointer
        } else {
            let shifted =
                super::super::transport_register(builder, established.place, alias.base_offset)?;
            let address_prov = super::super::provenance_for(builder, row);
            super::super::transport_at_byte_offset(
                builder,
                base_pointer,
                shifted,
                alias.base_offset,
                address_prov,
            )?
        };
        builder
            .transport
            .pointers
            .push((established.place, pointer));
        return Ok(());
    }
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(established.place)
        && shape.byte_size == vec_spec.total_bytes
        && !elements.is_empty()
    {
        if let Some(copy) = builder
            .transport
            .byte_slice_aliases
            .packed_chunk_copy(row.operation)
        {
            emit_packed_chunk_array_copy_into_vector_ssa(
                source,
                row,
                builder,
                established.place,
                vec_spec,
                copy,
            )?;
            return Ok(());
        }
        if elements.iter().all(|&element| element == elements[0])
            && let Some((_, lane_width)) = storage.element_offset(0)
            && super::super::vector_ssa::emit_splat_into_packed_vectors(
                builder,
                row,
                established.place,
                vec_spec,
                elements[0],
                storage.element(),
                lane_width,
            )?
        {
            return Ok(());
        }
        if vec_spec.chunk_bytes == 16
            && let Some((_, 8)) = storage.element_offset(0)
            && elements.len() == vec_spec.chunk_count() * 2
            && super::super::vector_ssa::emit_gpr64_pair_into_packed_vectors(
                builder,
                row,
                established.place,
                vec_spec,
                elements,
            )?
        {
            return Ok(());
        }
    }
    if establish_in_fragments(source, row, builder, established, storage, elements)? {
        return Ok(());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    if let Some(copy) = builder
        .transport
        .byte_slice_aliases
        .packed_chunk_copy(row.operation)
    {
        emit_packed_chunk_array_copy(source, row, builder, slot, established.place, pointer, copy)?;
        builder
            .transport
            .pointers
            .push((established.place, pointer));
        return Ok(());
    }
    if super::super::vector_ssa::emit_splat_into_stack_slot(
        builder,
        row,
        established.place,
        pointer,
        storage,
        elements,
    )? {
        builder
            .transport
            .pointers
            .push((established.place, pointer));
        return Ok(());
    }
    for (ordinal, &element) in elements.iter().enumerate() {
        if let Some((src_slot, integer)) = builder.resolve_wide(element) {
            if semantic_vocabulary::ClosedScalarType::Integer(integer) != storage.element() {
                return Err(SelectedInstructionError::custody());
            }
            let offset = storage
                .element_byte_offset(ordinal)
                .ok_or_else(SelectedInstructionError::custody)?;
            crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                builder, row, src_slot, integer, pointer, offset,
            )?;
            continue;
        }
        let (offset, width) = storage
            .element_offset(ordinal)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (_, value, _, actual) = builder
            .resolve(element)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        if actual != storage.element() {
            return Err(SelectedInstructionError::custody());
        }
        super::super::store_scalar_to_place(
            builder,
            row,
            established.place,
            pointer,
            offset,
            width,
            element,
            value,
        )?;
    }
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::establish;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::OpenBlock;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use crate::instruction_selection::selection::value_transport;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturn,
        LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedImageAddressReference,
        SelectedInstructionKind,
    };
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue, MachineId,
        OperationId, PlaceId, StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication};
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralOperationResult, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn run_scalar_array(pooled: bool) -> (bool, usize, usize) {
        let mut out = (false, 0, 0);
        with_builder(NativeTarget::host(), |builder, _| {
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let mut names = TerminalIdentityTableBuilder::default();
            let u32_ty = StructuralTypeId::new(1).unwrap();
            let array_type = StructuralTypeId::new(2).unwrap();
            let u32_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            );
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: u32_ty,
                    identity: names.intern("u32"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(u32_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: array_type,
                    identity: names.intern("[u32; 2]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: u32_ty,
                        length: ArrayExtent::Literal(2),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::new(types.iter()).unwrap();
            let storage = layouts.scalar_array_storage(array_type).unwrap();
            let arr_op = OperationId::new(10).unwrap();
            let arr_place = PlaceId::new(1).unwrap();
            let v0 = ValueId::new(1).unwrap();
            let v1 = ValueId::new(2).unwrap();
            let closed_u32 = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            );
            let site0 = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 0,
            };
            let site1 = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 1,
            };
            let r0 = builder.register(v0, site0, closed_u32).unwrap();
            let r1 = builder.register(v1, site1, closed_u32).unwrap();
            builder.definitions.push((v0, r0, site0, closed_u32));
            builder.definitions.push((v1, r1, site1, closed_u32));
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(1), r0, Default::default())
                .unwrap();
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(2), r1, Default::default())
                .unwrap();
            let row = LegalizedScalarInstruction {
                operation: arr_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishScalarArray {
                    result: StructuralOperationResult {
                        place: arr_place,
                        structural_type: array_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    elements: vec![v0, v1].into(),
                    storage,
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
            };
            let publication = NativeFunctionPublication {
                machine: MachineId::new(1).unwrap(),
                operation_count: 1,
                sites: vec![(
                    operation_evidence::provenance::PsiProvenance::Operation(arr_op),
                    0,
                )],
                byte_literals: vec![NativeByteLiteral {
                    operation: arr_op,
                    place: arr_place,
                    alignment: 4,
                    bytes: Arc::from([1, 0, 0, 0, 2, 0, 0, 0].as_slice()),
                }],
                call_targets: Vec::new(),
            };
            builder.publication = pooled.then(|| &*Box::leak(Box::new(publication)));
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::host()),
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap();
            let function = crate::test_support::fixtures::FunctionFixture {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: block_id,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: types.into(),
                    parameters: std::sync::Arc::from([]),
                    structural_places: std::sync::Arc::from([]),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                blocks: vec![crate::test_support::fixtures::BlockFixture {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![row.clone()],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new().into(),
                    }),
                }],
            };
            let fixture = crate::test_support::fixture_slab(function.clone());
            let geometries = NativeGeometries::new(
                std::iter::once(fixture.header().native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let required = value_transport::required_values(
                &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
                &[],
                value_transport::DemandInputs {
                    publication: builder.publication,
                    ..Default::default()
                },
            );
            assert_eq!(required.contains(&v0), !pooled);
            assert_eq!(required.contains(&v1), !pooled);
            let (declaration, inputs) = fixture.header().native_layout_inputs();
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
            establish(&source, &super::EmissionRow::fixture(&row), builder).unwrap();
            let has_image_address = builder.instructions.iter().any(|ins| {
                matches!(
                    ins.kind,
SelectedInstructionKind::ImageAddress {reference} if builder.payloads.image(reference)==Some(SelectedImageAddressReference::ByteLiteral{operation:arr_op,place:arr_place})
                )
            });
            out = (
                has_image_address,
                builder.transport.local_slots.len(),
                builder.instructions.len(),
            );
        });
        out
    }

    #[test]
    fn pooled_constant_scalar_array_emits_image_address_without_local_slot() {
        let (has_image_address, local_slots, instruction_count) = run_scalar_array(true);
        assert!(has_image_address);
        assert_eq!(local_slots, 0);
        // Two setup constants + one ImageAddress (zero FrameAddress or element stores).
        assert_eq!(instruction_count, 3);
    }

    #[test]
    fn unpooled_scalar_array_retains_local_slot_and_element_stores() {
        let (has_image_address, local_slots, instruction_count) = run_scalar_array(false);
        assert!(!has_image_address);
        assert_eq!(local_slots, 1);
        assert!(instruction_count > 3);
    }

    #[test]
    fn contiguous_byte_slice_array_aliases_shared_view_and_rejects_mutable_or_reordered() {
        use super::{ByteSliceArrayAlias, ByteSliceArrayAliasPlan};
        use crate::instruction_selection::selection::structural::aggregates::place_aliasing::PlaceAliasingFacts;
        use legalized_operations::LegalizedValueDefinition;
        use semantic_vocabulary::ObligationId;
        use terminal_psi::{
            ByteSequenceCarrier, StructuralAccess, StructuralArgument,
            StructuralParameterDeclaration,
        };

        let make_case = |offsets: [u64; 4], access: StructuralAccess| {
            let block_id = BlockId::new(1).unwrap();
            let mut names = TerminalIdentityTableBuilder::default();
            let u8_ty = StructuralTypeId::new(1).unwrap();
            let array_type = StructuralTypeId::new(2).unwrap();
            let slice_type = StructuralTypeId::new(3).unwrap();
            let u8_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            );
            let u8_closed = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            );
            let u64_closed = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            );
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: u8_ty,
                    identity: names.intern("u8"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(u8_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: array_type,
                    identity: names.intern("[u8; 4]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: u8_ty,
                        length: ArrayExtent::Literal(4),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: slice_type,
                    identity: names.intern("@[u8]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access: Some(access),
                    }),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::new(types.iter()).unwrap();
            let storage = layouts.scalar_array_storage(array_type).unwrap();
            let source_place = PlaceId::new(1).unwrap();
            let arr_place = PlaceId::new(2).unwrap();
            let len_val = ValueId::new(1).unwrap();
            let site = |node| operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node,
            };
            let mut instructions = vec![LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: len_val,
                    definition_site: site(0),
                    scalar_type: u64_closed,
                }),
                kind: LegalizedScalarInstructionKind::ByteSequenceLength {
                    source: StructuralArgument {
                        place: source_place,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    indices: Vec::new().into(),
                    length_byte_offset: 8,
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
            }];
            let mut elem_vals = Vec::new();
            let mut const_vals = Vec::new();
            for (element_index, offset) in offsets.into_iter().enumerate() {
                let c_id = 10 + (element_index as u64) * 2;
                let r_id = 11 + (element_index as u64) * 2;
                let c_op = OperationId::new(c_id).unwrap();
                let r_op = OperationId::new(r_id).unwrap();
                let c_val = ValueId::new(c_id).unwrap();
                let r_val = ValueId::new(r_id).unwrap();
                const_vals.push(c_val);
                elem_vals.push(r_val);
                instructions.push(LegalizedScalarInstruction {
                    operation: c_op,
                    result: Some(LegalizedValueDefinition {
                        value: c_val,
                        definition_site: site(1 + (element_index as u32) * 2),
                        scalar_type: u64_closed,
                    }),
                    kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(
                        u128::from(offset),
                    )),
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: c_id,
                        output: c_id + 1,
                    },
                    ownership: Vec::new().into(),
                });
                instructions.push(LegalizedScalarInstruction {
                    operation: r_op,
                    result: Some(LegalizedValueDefinition {
                        value: r_val,
                        definition_site: site(2 + (element_index as u32) * 2),
                        scalar_type: u8_closed,
                    }),
                    kind: LegalizedScalarInstructionKind::ByteSequenceRead {
                        source: StructuralArgument {
                            place: source_place,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new().into(),
                        },
                        indices: Vec::new().into(),
                        index: c_val,
                        length: len_val,
                        obligation: ObligationId::new(1 + element_index as u64).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: r_id,
                        output: r_id + 1,
                    },
                    ownership: Vec::new().into(),
                });
            }
            let arr_op = OperationId::new(30).unwrap();
            instructions.push(LegalizedScalarInstruction {
                operation: arr_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishScalarArray {
                    result: StructuralOperationResult {
                        place: arr_place,
                        structural_type: array_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    elements: elem_vals.clone().into(),
                    storage,
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 30,
                    output: 31,
                },
                ownership: Vec::new().into(),
            });
            let slice_shape = calling_conventions::ValueShape::integer(16, 8);
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::host()),
                &CallSignature {
                    parameters: vec![slice_shape],
                    result: None,
                },
            )
            .unwrap();
            let function = crate::test_support::fixtures::FunctionFixture {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: Vec::new(),
                entry_block: block_id,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: types.into(),
                    parameters: std::sync::Arc::from([
                        legalized_operations::LegalizedCallUnitParameter {
                            semantic: StructuralParameterDeclaration {
                                position: 0,
                                place: source_place,
                                structural_type: slice_type,
                                access: StructuralAccess::Owned,
                                multiplicity: StructuralMultiplicity::Unrestricted,
                                qualifications: Vec::new().into(),
                                projected_qualifications: Vec::new().into(),
                                additional_input_qualifications: Vec::new().into(),
                            },
                            target: target_vocabulary::TargetStructuralParameter {
                                place: source_place,
                                structural_type: slice_type,
                                multiplicity: StructuralMultiplicity::Unrestricted,
                                access: StructuralAccess::Owned,
                                projected_qualifications: Vec::new().into(),
                                shape: slice_shape,
                                placement: call_plan.parameters[0].clone(),
                            },
                        },
                    ]),
                    structural_places: std::sync::Arc::from([]),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                blocks: vec![crate::test_support::fixtures::BlockFixture {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions,
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 31,
                            output: 32,
                        },
                        ownership: Vec::new().into(),
                    }),
                }],
            };
            let fixture = crate::test_support::fixture_slab(function.clone());
            let geometries = NativeGeometries::new(
                std::iter::once(fixture.header().native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let (declaration, inputs) = fixture.header().native_layout_inputs();
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
            let aliasing = PlaceAliasingFacts::analyze(&source, false);
            let plan = ByteSliceArrayAliasPlan::analyze(
                &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
                &aliasing,
                None,
            );
            let required = value_transport::required_values(
                &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
                &[],
                value_transport::DemandInputs {
                    byte_slice_aliases: Some(&plan),
                    ..Default::default()
                },
            );
            (plan, required, arr_op, source_place, elem_vals, const_vals)
        };

        // Positive: contiguous offsets [4, 5, 6, 7] on shared `@[u8]` alias cleanly
        // and drop all 4 ByteSequenceRead results and their 4 constant indices.
        let (plan, required, arr_op, source_place, elem_vals, const_vals) =
            make_case([4, 5, 6, 7], StructuralAccess::SharedBorrow);
        assert_eq!(
            plan.alias(arr_op),
            Some(ByteSliceArrayAlias {
                operation: arr_op,
                sequence: source_place,
                base_offset: 4,
            })
        );
        for value_id in elem_vals.iter().chain(const_vals.iter()) {
            assert!(
                !required.contains(value_id),
                "expected {value_id:?} to be elided"
            );
        }

        // Negative: non-contiguous offsets [0, 2, 1, 3] must not alias.
        let (reordered, _, arr_op, _, _, _) =
            make_case([0, 2, 1, 3], StructuralAccess::SharedBorrow);
        assert_eq!(reordered.alias(arr_op), None);

        // Negative: mutable `@mutable [u8]` slice must not alias.
        let (mutable, _, arr_op, _, _, _) =
            make_case([0, 1, 2, 3], StructuralAccess::MutableBorrow);
        assert_eq!(mutable.alias(arr_op), None);
    }

    #[test]
    fn immutable_byte_seq_set_handles_dense_and_high_places() {
        let mut set = super::ImmutableByteSeqSet::default();
        assert!(set.is_empty());
        for id in [1u64, 64, 255] {
            let place = PlaceId::new(id).unwrap();
            assert!(set.insert(place));
            assert!(!set.insert(place));
            assert!(set.contains(place));
        }
        assert!(!set.is_empty());
        for step in (0u64..36).rev() {
            let place = PlaceId::new(300 + step * 7).unwrap();
            assert!(set.insert(place));
            assert!(!set.insert(place));
        }
        assert!(set.overflow_slots.is_some());
        for step in 0u64..36 {
            assert!(set.contains(PlaceId::new(300 + step * 7).unwrap()));
        }
        assert!(!set.contains(PlaceId::new(9999).unwrap()));
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ArrayUse {
        None,
        Read,
        DeferredRead,
        ObserveAddress,
        Escapes,
    }

    fn run_runtime_array(
        target: NativeTarget,
        lane_bits: u16,
        lane_count: u64,
        allow_vector128_copy: bool,
        homogeneous: bool,
        usage: ArrayUse,
    ) -> (usize, usize, usize, usize) {
        let mut counts = (0usize, 0usize, 0usize, 0usize);
        with_builder(target, |builder, _| {
            builder.allow_vector128_copy = allow_vector128_copy;
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let mut names = TerminalIdentityTableBuilder::default();
            let element_type = StructuralTypeId::new(1).unwrap();
            let array_type = StructuralTypeId::new(2).unwrap();
            let elem_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, lane_bits).unwrap(),
            );
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: element_type,
                    identity: names.intern("lane"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(elem_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: array_type,
                    identity: names.intern("splat_array"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: element_type,
                        length: ArrayExtent::Literal(lane_count),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::new(types.iter()).unwrap();
            let storage = layouts.scalar_array_storage(array_type).unwrap();
            let array_op = OperationId::new(20).unwrap();
            let array_place = PlaceId::new(1).unwrap();
            let first_val = ValueId::new(1).unwrap();
            let second_val = ValueId::new(2).unwrap();
            let closed_elem = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, lane_bits).unwrap(),
            );
            let site_first = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 0,
            };
            let site_second = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 1,
            };
            let first_register = builder
                .register(first_val, site_first, closed_elem)
                .unwrap();
            let second_register = builder
                .register(second_val, site_second, closed_elem)
                .unwrap();
            builder
                .definitions
                .push((first_val, first_register, site_first, closed_elem));
            builder
                .definitions
                .push((second_val, second_register, site_second, closed_elem));
            builder
                .emit_materialize_i64(
                    IntegerValue::Unsigned(7),
                    first_register,
                    Default::default(),
                )
                .unwrap();
            builder
                .emit_materialize_i64(
                    IntegerValue::Unsigned(9),
                    second_register,
                    Default::default(),
                )
                .unwrap();
            let mut elements = vec![first_val; lane_count as usize];
            if !homogeneous {
                elements[1] = second_val;
            }
            let row = LegalizedScalarInstruction {
                operation: array_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishScalarArray {
                    result: StructuralOperationResult {
                        place: array_place,
                        structural_type: array_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    elements: elements.into(),
                    storage,
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
            };
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap();
            let mut instructions = vec![row.clone()];
            let mut places = vec![terminal_psi::StructuralPlaceDeclaration {
                id: array_place,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: array_op,
                    structural_type: array_type,
                },
            }];
            let shape = storage.shape();
            let mut read_place = array_place;
            if usage == ArrayUse::DeferredRead {
                read_place = PlaceId::new(2).unwrap();
                let producer = OperationId::new(21).unwrap();
                places.push(terminal_psi::StructuralPlaceDeclaration {
                    id: read_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer,
                        structural_type: array_type,
                    },
                });
                let mut result = row.kind.get_structural_result().unwrap().clone();
                result.place = read_place;
                instructions.push(LegalizedScalarInstruction {
                    operation: producer,
                    kind: LegalizedScalarInstructionKind::EstablishStructuralLocal {
                        result: result.clone(),
                        shape,
                    },
                    ..row.clone()
                });
                instructions.push(LegalizedScalarInstruction {
                    operation: OperationId::new(22).unwrap(),
                    kind: LegalizedScalarInstructionKind::StoreStructuralField {
                        streaming: false,
                        destination: operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult { producer, result },
                        path: Vec::new().into(),
                        field: None,
                        value: array_place,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new().into(),
                    },
                    ..row.clone()
                });
            }
            if usage != ArrayUse::None {
                let facts: Vec<_> = places
                    .iter()
                    .map(|place| operation_operands::place_facts::PlaceFact {
                        place: place.id,
                        structural_type: array_type,
                        byte_size: shape.byte_size,
                        alignment: shape.alignment,
                        reg_class: operation_operands::place_facts::PlaceRegisterClass::Aggregate,
                        escapes_address: usage == ArrayUse::Escapes,
                    })
                    .collect();
                builder.transport.place_facts = Box::leak(facts.into_boxed_slice());
                builder.transport.place_facts_sorted = true;
                instructions.push(LegalizedScalarInstruction {
                    operation: OperationId::new(23).unwrap(),
                    result: Some(legalized_operations::LegalizedValueDefinition {
                        value: ValueId::new(3).unwrap(),
                        definition_site:
                            operation_evidence::provenance::ValueDefinitionSite::Node {
                                block: block_id,
                                node: instructions.len() as u32,
                            },
                        scalar_type: closed_elem,
                    }),
                    kind: LegalizedScalarInstructionKind::PrimitiveScalarRead {
                        source: read_place,
                        path: vec![terminal_psi::StructuralPathSegment::FixedIndex(1)].into(),
                        indices: Vec::new().into(),
                        storage_scalar: elem_scalar,
                    },
                    ..row.clone()
                });
            }
            if usage == ArrayUse::ObserveAddress {
                instructions.push(LegalizedScalarInstruction {
                    operation: OperationId::new(24).unwrap(),
                    kind: LegalizedScalarInstructionKind::ObserveStorageLocation {
                        query: terminal_psi::StorageLocationQuery::Address,
                        source: array_place,
                        path: Vec::new().into(),
                        indices: Vec::new().into(),
                    },
                    ..row.clone()
                });
            }
            let legalized = crate::test_support::fixtures::FunctionFixture {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                entry_block: block_id,
                parameters: Vec::new(),
                structural: Some(LegalizedStructuralContract {
                    parameters: std::sync::Arc::from([]),
                    result: None,
                    structural_types: types.into(),
                    structural_places: places.into(),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                blocks: vec![crate::test_support::fixtures::BlockFixture {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions,
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new().into(),
                    }),
                }],
            };
            let fixture = crate::test_support::fixture_slab(legalized.clone());
            let geometries = NativeGeometries::new(
                std::iter::once(fixture.header().native_layout_inputs()),
                target,
            )
            .unwrap();
            let (declaration, inputs) = fixture.header().native_layout_inputs();
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
            builder.transport.place_aliasing = super::PlaceAliasingFacts::analyze(&source, false);
            establish(&source, &super::EmissionRow::fixture(&row), builder).unwrap();
            if usage == ArrayUse::DeferredRead {
                let instructions = &legalized.blocks[0].instructions;
                super::super::super::structural_local::establish(
                    &source,
                    &super::EmissionRow::fixture(&instructions[1]),
                    builder,
                )
                .unwrap();
                super::super::leaf_copy::reseat(
                    &source,
                    &super::EmissionRow::fixture(&instructions[2]),
                    builder,
                )
                .unwrap();
            }
            if matches!(usage, ArrayUse::Read | ArrayUse::DeferredRead) && shape.byte_size <= 64 {
                assert!(builder.transport.local_slots.is_empty());
                assert!(
                    builder
                        .pending_provenance
                        .operations_slice()
                        .contains(&array_op)
                );
                let read = legalized.blocks[0].instructions.last().unwrap();
                let output =
                    super::super::super::read(&source, builder, &super::EmissionRow::fixture(read))
                        .unwrap();
                assert!(
                    output == second_register
                        || builder.instructions.last().unwrap().operands[0].virtual_register
                            == second_register
                );
                assert!(builder.transport.memory.is_empty());
            }
            let broadcast_count = builder
                .instructions
                .iter()
                .filter(|instruction| {
                    matches!(
                        instruction.kind,
                        SelectedInstructionKind::PackedBroadcastGpr { .. }
                    )
                })
                .count();
            let packed_store128_count = builder
                .instructions
                .iter()
                .filter(|instruction| {
                    matches!(
                        instruction.kind,
                        SelectedInstructionKind::PackedStore128 { .. }
                    )
                })
                .count();
            let packed_store64_count = builder
                .instructions
                .iter()
                .filter(|instruction| {
                    matches!(
                        instruction.kind,
                        SelectedInstructionKind::PackedStore64 { .. }
                    )
                })
                .count();
            let scalar_store_count = builder
                .instructions
                .iter()
                .filter(|instruction| {
                    matches!(instruction.kind, SelectedInstructionKind::Store { .. })
                })
                .count();
            counts = (
                broadcast_count,
                packed_store128_count,
                packed_store64_count,
                scalar_store_count,
            );
        });
        counts
    }

    #[test]
    fn fixed_index_reads_keep_small_runtime_arrays_in_registers_until_their_address_escapes() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (bits, count) in [(8, 64), (16, 8), (32, 2), (64, 8)] {
                for usage in [ArrayUse::Read, ArrayUse::DeferredRead] {
                    assert_eq!(
                        run_runtime_array(target, bits, count, true, false, usage),
                        (0, 0, 0, 0)
                    );
                }
            }
            for usage in [ArrayUse::ObserveAddress, ArrayUse::Escapes] {
                assert_eq!(run_runtime_array(target, 32, 2, true, false, usage).3, 2);
            }
            assert_eq!(
                run_runtime_array(target, 64, 9, true, false, ArrayUse::Read).3,
                9
            );
        }
    }

    #[test]
    fn homogeneous_runtime_splat_stack_fallback_emits_broadcast_and_packed_store() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (lane_bits, lane_count) in [(8u16, 16u64), (16, 8), (32, 4), (64, 2)] {
                let (broadcasts, stores128, stores64, scalar_stores) =
                    run_runtime_array(target, lane_bits, lane_count, true, true, ArrayUse::None);
                assert_eq!(
                    (broadcasts, stores128, stores64, scalar_stores),
                    (1, 1, 0, 0),
                    "expected 1 PackedBroadcastGpr + 1 PackedStore128 and 0 scalar stores for {lane_bits}x{lane_count} on {target:?}"
                );
            }
            let (broadcasts, stores128, stores64, scalar_stores) =
                run_runtime_array(target, 8, 8, true, true, ArrayUse::None);
            assert_eq!(
                (broadcasts, stores128, stores64, scalar_stores),
                (1, 0, 1, 0)
            );

            let (broadcasts_off, stores128_off, _, scalar_off) =
                run_runtime_array(target, 8, 16, false, true, ArrayUse::None);
            assert_eq!((broadcasts_off, stores128_off, scalar_off), (0, 0, 16));

            let (broadcasts_mixed, stores128_mixed, _, scalar_mixed) =
                run_runtime_array(target, 8, 16, true, false, ArrayUse::None);
            assert_eq!(
                (broadcasts_mixed, stores128_mixed, scalar_mixed),
                (0, 0, 16)
            );
        }
    }
}
