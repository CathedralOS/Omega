// Scalar array establishment lowering and contiguous shared byte-slice aliasing analysis
// so `[u8; N]` arrays read sequentially from an immutable `@[u8]` view alias its backing bytes directly.

use super::super::{Builder, LegalizedScalarInstruction, local_storage};
use super::place_aliasing::PlaceAliasingFacts;
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::{LegalizedScalarFunction, LegalizedScalarInstructionKind as Kind};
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

#[derive(Default)]
pub(crate) struct ByteSliceArrayAliasPlan {
    aliases: Vec<ByteSliceArrayAlias>, // Sorted by `operation` for binary search during selection.
    elidable_reads: Vec<OperationId>, // Sorted, deduped `ByteSequenceRead` ops rendered dead when their array aliases.
}

const IMMUTABLE_SEQ_INLINE_BITS: usize = 256;
const IMMUTABLE_SEQ_OVERFLOW_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

// SplitMix64 finalizer to spread sequential `PlaceId` values across the power-of-two overflow table.
#[inline]
fn hash_place_id(place: PlaceId) -> u64 {
    let mut mixed = place.get();
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

#[derive(Default)]
struct ImmutableByteSeqSet {
    inline_words: [u64; 4], // Inline 256-bit bitset covering `PlaceId` values < 256 without heap allocation.
    overflow_entries: Vec<PlaceId>, // High `PlaceId` values >= 256; scanned linearly until `overflow_slots` is allocated.
    overflow_slots: Option<Box<[u32]>>, // Power-of-two linear-probing index into `overflow_entries` once len > 16; `EMPTY_SLOT` marks unused.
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
            return self.overflow_entries.contains(&place);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_place_id(place) as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return false;
            }
            if self.overflow_entries[entry_slot as usize] == place {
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
        let entry_index = self.overflow_entries.len();
        self.overflow_entries.push(place);
        if self.overflow_slots.is_some() {
            if self.overflow_entries.len() * 2
                > self.overflow_slots.as_ref().map_or(0, |slots| slots.len())
            {
                self.rehash_overflow();
            } else {
                self.place_overflow_slot(entry_index);
            }
        } else if self.overflow_entries.len() > IMMUTABLE_SEQ_OVERFLOW_INLINE_LIMIT {
            self.rehash_overflow();
        }
        true
    }

    fn rehash_overflow(&mut self) {
        let slot_count = (self.overflow_entries.len() * 2)
            .next_power_of_two()
            .max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_place) in self.overflow_entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("immutable byte seq set exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "immutable byte seq set exceeded u32 limit"
            );
            let mut slot_position = (hash_place_id(entry_place) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.overflow_slots = Some(slots);
    }

    fn place_overflow_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("immutable byte seq set exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "immutable byte seq set exceeded u32 limit"
        );
        let place_hash = hash_place_id(self.overflow_entries[entry_index]);
        let Some(slots) = self.overflow_slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (place_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

impl ByteSliceArrayAliasPlan {
    /// Identify immutable `[u8; N]` scalar arrays built from consecutive
    /// constant-offset `ByteSequenceRead` operations on an immutable shared
    /// byte sequence (`@[u8]` parameter or subslice thereof) in the same block.
    /// Such arrays can alias the sequence's backing memory directly instead of
    /// copying `N` bytes onto a fresh stack slot.
    pub(crate) fn analyze(
        function: &LegalizedScalarFunction,
        place_aliasing: &PlaceAliasingFacts,
        publication: Option<&NativeFunctionPublication>,
    ) -> Self {
        let Some(structural) = function.structural.as_ref() else {
            return Self::default();
        };

        // Collect places backed by an immutable shared `@[u8]` parameter first
        // (O(params)) so functions without shared byte slices bail immediately
        // without scanning `function.blocks`.
        let mut immutable_byte_seqs = ImmutableByteSeqSet::default();
        for param in &structural.parameters {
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
            for row in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &row.kind {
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
                    _ => {}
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
            for row in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &row.kind {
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
                    _ => {}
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
            elidable_reads,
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
    pub(crate) fn is_aliased_array(&self, operation: OperationId) -> bool {
        self.aliases
            .binary_search_by_key(&operation, |alias_entry| alias_entry.operation)
            .is_ok()
    }

    #[inline]
    pub(crate) fn is_elidable_read(&self, operation: OperationId) -> bool {
        self.elidable_reads.binary_search(&operation).is_ok()
    }
}

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, storage, elements) =
        crate::instruction_selection::selection::scalar_array_input::storage(source, row)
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
        let addr_prov = super::super::provenance_for(builder, row);
        builder.emit(
            selected_instructions::SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: row.operation,
                    place: established.place,
                },
            },
            key,
            &[pointer],
            addr_prov,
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
            let addr_prov = super::super::provenance_for(builder, row);
            builder.emit_byte_view_address(backing, view.byte_offset, pointer, addr_prov)?;
            pointer
        } else {
            if alias.base_offset == 0 {
                builder.pending_provenance.operations.push(row.operation);
                builder
                    .pending_provenance
                    .work
                    .extend(row.work.iter().copied());
            }
            backing
        };
        let pointer = if alias.base_offset == 0 {
            base_pointer
        } else {
            let shifted =
                super::super::transport_register(builder, established.place, alias.base_offset)?;
            let addr_prov = super::super::provenance_for(builder, row);
            super::super::transport_at_byte_offset(
                builder,
                base_pointer,
                shifted,
                alias.base_offset,
                addr_prov,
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
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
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
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract,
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
            let arr_ty = StructuralTypeId::new(2).unwrap();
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
                    id: arr_ty,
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
            let storage = layouts.scalar_array_storage(arr_ty).unwrap();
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
                        structural_type: arr_ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                        qualification_establishments: Vec::new(),
                        claims: Vec::new(),
                    },
                    elements: vec![v0, v1],
                    storage,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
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
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: block_id,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: types.into(),
                    parameters: Vec::new(),
                    structural_places: Vec::new(),
                    entry_claims: Vec::new(),
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![row.clone()],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new(),
                    }),
                }],
            };
            let geometries = NativeGeometries::new(
                std::iter::once(function.native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let required = value_transport::required_values(
                &function,
                &[],
                value_transport::DemandInputs {
                    publication: builder.publication,
                    ..Default::default()
                },
            );
            assert_eq!(required.contains(&v0), !pooled);
            assert_eq!(required.contains(&v1), !pooled);
            let (decl, inputs) = function.native_layout_inputs();
            let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
            establish(&source, &row, builder).unwrap();
            let has_image_address = builder.instructions.iter().any(|ins| {
                matches!(
                    ins.kind,
                    SelectedInstructionKind::ImageAddress {
                        reference: SelectedImageAddressReference::ByteLiteral {
                            operation,
                            place,
                        }
                    } if operation == arr_op && place == arr_place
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
            let arr_ty = StructuralTypeId::new(2).unwrap();
            let slice_ty = StructuralTypeId::new(3).unwrap();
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
                    id: arr_ty,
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
                    id: slice_ty,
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
            let storage = layouts.scalar_array_storage(arr_ty).unwrap();
            let src_place = PlaceId::new(1).unwrap();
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
                        place: src_place,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new(),
                    },
                    indices: Vec::new(),
                    length_byte_offset: 8,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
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
                    work: Vec::new(),
                    effect: EffectLink {
                        input: c_id,
                        output: c_id + 1,
                    },
                    ownership: Vec::new(),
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
                            place: src_place,
                            access: StructuralAccess::SharedBorrow,
                            path: Vec::new(),
                        },
                        indices: Vec::new(),
                        index: c_val,
                        length: len_val,
                        obligation: ObligationId::new(1 + element_index as u64).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                    work: Vec::new(),
                    effect: EffectLink {
                        input: r_id,
                        output: r_id + 1,
                    },
                    ownership: Vec::new(),
                });
            }
            let arr_op = OperationId::new(30).unwrap();
            instructions.push(LegalizedScalarInstruction {
                operation: arr_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishScalarArray {
                    result: StructuralOperationResult {
                        place: arr_place,
                        structural_type: arr_ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                        qualification_establishments: Vec::new(),
                        claims: Vec::new(),
                    },
                    elements: elem_vals.clone(),
                    storage,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 30,
                    output: 31,
                },
                ownership: Vec::new(),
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
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: Vec::new(),
                entry_block: block_id,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: types.into(),
                    parameters: vec![legalized_operations::LegalizedCallUnitParameter {
                        semantic: StructuralParameterDeclaration {
                            position: 0,
                            place: src_place,
                            structural_type: slice_ty,
                            access: StructuralAccess::Owned,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            qualifications: Vec::new(),
                            projected_qualifications: Vec::new(),
                            additional_input_qualifications: Vec::new(),
                        },
                        target: target_vocabulary::TargetStructuralParameter {
                            place: src_place,
                            structural_type: slice_ty,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            access: StructuralAccess::Owned,
                            projected_qualifications: Vec::new(),
                            shape: slice_shape,
                            placement: call_plan.parameters[0].clone(),
                        },
                    }],
                    structural_places: Vec::new(),
                    entry_claims: Vec::new(),
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions,
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new(),
                        effect: EffectLink {
                            input: 31,
                            output: 32,
                        },
                        ownership: Vec::new(),
                    }),
                }],
            };
            let geometries = NativeGeometries::new(
                std::iter::once(function.native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let (decl, inputs) = function.native_layout_inputs();
            let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
            let aliasing = PlaceAliasingFacts::analyze(&source, false);
            let plan = ByteSliceArrayAliasPlan::analyze(&function, &aliasing, None);
            let required = value_transport::required_values(
                &function,
                &[],
                value_transport::DemandInputs {
                    byte_slice_aliases: Some(&plan),
                    ..Default::default()
                },
            );
            (plan, required, arr_op, src_place, elem_vals, const_vals)
        };

        // Positive: contiguous offsets [4, 5, 6, 7] on shared `@[u8]` alias cleanly
        // and drop all 4 ByteSequenceRead results and their 4 constant indices.
        let (plan, required, arr_op, src_place, elem_vals, const_vals) =
            make_case([4, 5, 6, 7], StructuralAccess::SharedBorrow);
        assert_eq!(
            plan.alias(arr_op),
            Some(ByteSliceArrayAlias {
                operation: arr_op,
                sequence: src_place,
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

    fn run_splat_stack_fallback(
        target: NativeTarget,
        lane_bits: u16,
        lane_count: u64,
        allow_vector128_copy: bool,
        homogeneous: bool,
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
            let elem_ty = StructuralTypeId::new(1).unwrap();
            let array_ty = StructuralTypeId::new(2).unwrap();
            let elem_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, lane_bits).unwrap(),
            );
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: elem_ty,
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
                    id: array_ty,
                    identity: names.intern("splat_array"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: elem_ty,
                        length: ArrayExtent::Literal(lane_count),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::new(types.iter()).unwrap();
            let storage = layouts.scalar_array_storage(array_ty).unwrap();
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
            let first_reg = builder
                .register(first_val, site_first, closed_elem)
                .unwrap();
            let second_reg = builder
                .register(second_val, site_second, closed_elem)
                .unwrap();
            builder
                .definitions
                .push((first_val, first_reg, site_first, closed_elem));
            builder
                .definitions
                .push((second_val, second_reg, site_second, closed_elem));
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(7), first_reg, Default::default())
                .unwrap();
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(9), second_reg, Default::default())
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
                        structural_type: array_ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                        qualification_establishments: Vec::new(),
                        claims: Vec::new(),
                    },
                    elements,
                    storage,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
            };
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap();
            let legalized = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                entry_block: block_id,
                parameters: Vec::new(),
                structural: Some(LegalizedStructuralContract {
                    parameters: Vec::new(),
                    result: None,
                    structural_types: types.into(),
                    structural_places: Vec::new(),
                    entry_claims: Vec::new(),
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![row.clone()],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new(),
                    }),
                }],
            };
            let geometries =
                NativeGeometries::new(std::iter::once(legalized.native_layout_inputs()), target)
                    .unwrap();
            let (decl, inputs) = legalized.native_layout_inputs();
            let source = NativeFunction::new(&legalized, geometries.get(decl, inputs).unwrap());
            establish(&source, &row, builder).unwrap();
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
    fn homogeneous_runtime_splat_stack_fallback_emits_broadcast_and_packed_store() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (lane_bits, lane_count) in [(8u16, 16u64), (16, 8), (32, 4), (64, 2)] {
                let (broadcasts, stores128, stores64, scalar_stores) =
                    run_splat_stack_fallback(target, lane_bits, lane_count, true, true);
                assert_eq!(
                    (broadcasts, stores128, stores64, scalar_stores),
                    (1, 1, 0, 0),
                    "expected 1 PackedBroadcastGpr + 1 PackedStore128 and 0 scalar stores for {lane_bits}x{lane_count} on {target:?}"
                );
            }
            let (broadcasts, stores128, stores64, scalar_stores) =
                run_splat_stack_fallback(target, 8, 8, true, true);
            assert_eq!(
                (broadcasts, stores128, stores64, scalar_stores),
                (1, 0, 1, 0)
            );

            let (broadcasts_off, stores128_off, _, scalar_off) =
                run_splat_stack_fallback(target, 8, 16, false, true);
            assert_eq!((broadcasts_off, stores128_off, scalar_off), (0, 0, 16));

            let (broadcasts_mixed, stores128_mixed, _, scalar_mixed) =
                run_splat_stack_fallback(target, 8, 16, true, false);
            assert_eq!(
                (broadcasts_mixed, stores128_mixed, scalar_mixed),
                (0, 0, 16)
            );
        }
    }
}
