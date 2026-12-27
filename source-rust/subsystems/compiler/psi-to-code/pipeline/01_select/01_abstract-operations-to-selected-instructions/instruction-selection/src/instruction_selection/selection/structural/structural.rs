// We select place-backed structural operations in the ordinary instruction stream,
// managing per-function `Transport` state and dispatching record, case, array,
// local-storage, reference, runtime-address, activation-claim, and native-code-layout
// operations alongside `views_and_bytes`, `access_lifecycles`, and `interrupts`.
//
// `Transport` is the per-function side table that bridges legalized structural places
// to selected virtual registers and frame slots:
//   - `pointers` maps each materialized structural place to its base-address register.
//   - `views` and `element_views` stay sorted by `PlaceId` so subslice reads/writes
//     can binary-search `(backing_pointer, byte_offset, length)` without spilling a
//     16-byte descriptor slot unless a consumer needs an address.
//   - `fragments` and `packed_vectors` hold register-promoted scalar or 128-bit SIMD
//     places that never need a stack home.
//   - `local_slots`, `slots`, `calls`, `memory`, and `settlements` accumulate the
//     frame/ABI/provenance tables consumed by register allocation and emission.

// Scope boundary: this module handles intra-block structural instruction selection
// and place-address helpers. Cross-block control-flow layout, jump contraction,
// and constant hoisting live in `selection::transport`.

pub(crate) use crate::instruction_selection::SelectedInstructionError;
pub(crate) use crate::instruction_selection::selection::byte_view_homes::ByteViewHomes;
pub(crate) use crate::instruction_selection::selection::construction::scalar_graph::call_arguments::{
    invocation_memory_origin, invocation_provenance,
};
pub(crate) use crate::instruction_selection::selection::construction::scalar_graph::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, ScalarType, SelectedBlockId,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance, ValueLocation,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
pub(crate) use crate::instruction_selection::selection::element_view_homes::ElementViewHomes;
pub(crate) use calling_conventions::IndirectPointerLocation;
pub(crate) use legalized_operations::LegalizedScalarInstruction;
pub(crate) use optimization_core::AcceptedObligationFactIdentity;
pub(crate) use selected_instructions::{
    SelectedBoundarySettlement, SelectedCallContract, SelectedMemoryAccess,
    SelectedMemoryAccessRole, SelectedOutgoingArgumentSlot,
};
pub(crate) use semantic_vocabulary::{
    IntegerType, IntegerValue, ObligationId, OperationId, PlaceId, ValueId,
};
pub(crate) use terminal_psi::StructuralAccess;

#[path = "access_lifecycles/access_lifecycles.rs"]
pub(crate) mod access_lifecycles;
pub(crate) mod aggregates;
pub(crate) mod block_views;
pub(crate) mod entry;
pub(crate) mod interrupts;
pub(crate) mod references;
pub(crate) mod scalars;
pub(crate) mod storage;
pub(crate) mod vector_ssa;
pub(crate) mod views_and_bytes;

pub(crate) use aggregates::{
    case_membership, indirect_results, leaf_copy, record, scalar_array, scalar_case,
    structural_array, zero_fill, zeroed,
};
pub(crate) use block_views::block_entry;
pub(crate) use case_membership::observe;
pub(crate) use descriptor_tables::emit as descriptor_tables;
pub(crate) use entry::entry;
pub(crate) use interrupts::{
    interrupt_installation, interrupt_installation_calls, interrupt_installation_guards,
    static_interrupts,
};
pub(crate) use local_storage::{
    PresentedDescriptor, byte_field_argument, descriptor as stage_descriptor, fixed_array_argument,
};
pub(crate) use primitive_locals::{global_descriptor_table, read};
pub(crate) use references::{descriptor_operands, descriptor_tables, reference, runtime_address};
pub(crate) use scalars::{
    atomic_outcome, encoded_scalar, fragmented_scalar, ieee_float_classify, packed_integer,
    scalar_store,
};
pub(crate) use storage::{
    activation_storage, core_resident, local_storage, native_code_layout, primitive_locals,
    structural_local,
};
pub(crate) use views_and_bytes::{
    byte_concatenation, byte_copy, byte_field_read, byte_field_store, byte_view_field_store,
    byte_views, element_establishment, element_view_write, element_views, literals, subslice,
};

pub(crate) use byte_field_read::read_byte as byte_field_read;
pub(crate) use byte_views::{byte_equal, byte_observation, byte_predicate};
pub(crate) use element_views::element_observation;

pub(crate) fn establish_atomic_outcome(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    observed: VirtualRegisterId,
    expected: VirtualRegisterId,
    scalar: semantic_vocabulary::ClosedScalarType,
) -> Result<(), SelectedInstructionError> {
    atomic_outcome::establish(source, row, builder, observed, expected, scalar)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TransportFragment {
    pub(crate) place: PlaceId, // Structural place owning this register-held slice.
    pub(crate) byte_offset: u32, // Byte offset of this slice within `place`.
    pub(crate) byte_size: u32, // Width of the slice in bytes (1..=16).
    pub(crate) register: VirtualRegisterId, // Virtual register carrying the slice's bits.
}

#[derive(Default)]
pub(crate) struct Transport<'a> {
    // Per-function ABI and place-to-register homes.
    pub(crate) direct_slices: Vec<(PlaceId, [VirtualRegisterId; 2])>,
    pub(crate) parameter_homes: Vec<bool>, // Indexed by parameter; true if spilled to a home slot.
    pub(crate) result_pointer: Option<VirtualRegisterId>, // Indirect return-value pointer, if any.
    pub pointers: Vec<(PlaceId, VirtualRegisterId)>, // Materialized base pointers by place.
    pub(crate) views: Vec<ByteViewHomes>,  // Kept sorted by `place` for binary search.
    pub(crate) element_views: Vec<ElementViewHomes>, // Kept sorted by `place` for binary search.
    pub(crate) fragments: Vec<TransportFragment>, // Register-held sub-word or vector slices.
    pub(crate) packed_vectors: Vec<vector_ssa::PackedVectorChunk>, // Register-resident 16/32/64-byte SIMD chunks by `(place, byte_offset)`.
    pub(crate) vector_ssa: vector_ssa::VectorSsaPlan,
    pub(crate) place_facts: &'a [operation_operands::place_facts::PlaceFact],
    pub(crate) place_facts_sorted: bool,
    // Frame slots, call contracts, and provenance logs emitted for downstream stages.
    pub slots: Vec<SelectedOutgoingArgumentSlot>,
    pub(crate) slot_index: Vec<u32>, // Open-addressed linear-probing index into `slots` (`u32::MAX` = empty).
    pub local_slots: Vec<selected_instructions::SelectedLocalStorageSlot>,
    pub calls: Vec<SelectedCallContract>,
    pub normalized_foreign_calls: Vec<selected_instructions::SelectedNormalizedForeignCall>,
    pub memory: Vec<SelectedMemoryAccess>,
    pub settlements: Vec<SelectedBoundarySettlement>,
    // Precomputed aliasing and copy-elision plans.
    pub(crate) owned_copies: Vec<OwnedCopy>,
    pub(crate) place_aliasing: aggregates::place_aliasing::PlaceAliasingFacts,
    pub(crate) byte_slice_aliases: aggregates::scalar_array::ByteSliceArrayAliasPlan,
}

/// A whole copy of an owned block parameter into a fresh slot, which
/// `shared_parameters::share` may dissolve once it knows neither copy is
/// written.
pub(crate) struct OwnedCopy {
    pub(crate) operation: OperationId,
    pub(crate) slot: selected_instructions::LocalStorageSlotId,
    pub(crate) place: PlaceId,
    pub(crate) source: VirtualRegisterId,
    /// The instructions that copy the bytes, by position.
    pub(crate) instructions: std::ops::Range<u32>,
}

fn hash_outgoing_slot_id(slot: selected_instructions::OutgoingArgumentSlotId) -> u64 {
    let (kind_tag, site_id, ordinal) = match slot.invocation_site {
        semantic_vocabulary::InvocationSite::Operation(operation) => (0u64, operation.get(), 0u32),
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => (1u64, edge.get(), 0u32),
        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => (2u64, edge.get(), 0u32),
        semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => (3u64, edge.get(), action_ordinal),
    };
    let role_tag = match slot.role {
        selected_instructions::OutgoingArgumentSlotRole::Argument => 0u64,
        selected_instructions::OutgoingArgumentSlotRole::ValueCopy => 1u64,
    };
    let mut hash = site_id.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    hash ^= (u64::from(slot.argument_index) << 32) | u64::from(ordinal);
    hash = hash.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    hash ^= (kind_tag << 1) | role_tag;
    hash ^= hash >> 30;
    hash = hash.wrapping_mul(0x94d0_49bb_1331_11eb);
    hash ^ (hash >> 31)
}

impl Transport<'_> {
    pub(crate) fn contains_outgoing_slot(
        &self,
        id: selected_instructions::OutgoingArgumentSlotId,
    ) -> bool {
        if self.slot_index.is_empty() {
            return self.slots.iter().any(|existing| existing.id == id);
        }
        let mask = self.slot_index.len() - 1;
        let mut bucket = (hash_outgoing_slot_id(id) as usize) & mask;
        loop {
            let entry = self.slot_index[bucket];
            if entry == u32::MAX {
                return false;
            }
            if self.slots[entry as usize].id == id {
                return true;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    pub(crate) fn push_outgoing_slot(&mut self, slot: SelectedOutgoingArgumentSlot) {
        let index = u32::try_from(self.slots.len()).expect("outgoing slot count fits in u32");
        let id = slot.id;
        self.slots.push(slot);
        if self.slots.len() <= 4 && self.slot_index.is_empty() {
            return;
        }
        if self.slot_index.is_empty()
            || self.slots.len().saturating_mul(4) >= self.slot_index.len().saturating_mul(3)
        {
            let new_len = (self.slots.len().saturating_mul(2))
                .next_power_of_two()
                .max(16);
            self.slot_index.clear();
            self.slot_index.resize(new_len, u32::MAX);
            let mask = new_len - 1;
            for (slot_index, existing) in self.slots.iter().enumerate() {
                let mut bucket = (hash_outgoing_slot_id(existing.id) as usize) & mask;
                while self.slot_index[bucket] != u32::MAX {
                    bucket = (bucket + 1) & mask;
                }
                self.slot_index[bucket] =
                    u32::try_from(slot_index).expect("outgoing slot index fits in u32");
            }
            return;
        }
        let mask = self.slot_index.len() - 1;
        let mut bucket = (hash_outgoing_slot_id(id) as usize) & mask;
        while self.slot_index[bucket] != u32::MAX {
            bucket = (bucket + 1) & mask;
        }
        self.slot_index[bucket] = index;
    }

    pub(crate) fn packed_vector_chunk(
        &self,
        place: PlaceId,
        byte_offset: u32,
        byte_width: u32,
    ) -> Option<VirtualRegisterId> {
        self.packed_vectors
            .iter()
            .find(|chunk| {
                chunk.place == place
                    && chunk.byte_offset == byte_offset
                    && chunk.byte_width == byte_width
            })
            .map(|chunk| chunk.register)
    }

    pub(crate) fn has_packed_vector(&self, place: PlaceId) -> bool {
        self.packed_vectors.iter().any(|chunk| chunk.place == place)
    }

    pub(crate) fn push_packed_vector(
        &mut self,
        place: PlaceId,
        byte_offset: u32,
        byte_width: u32,
        register: VirtualRegisterId,
    ) {
        self.packed_vectors.push(vector_ssa::PackedVectorChunk {
            place,
            byte_offset,
            byte_width,
            register,
        });
    }

    pub(crate) fn forward_packed_vectors(&mut self, source: PlaceId, destination: PlaceId) -> bool {
        let existing_len = self.packed_vectors.len();
        let mut forwarded = false;
        for index in 0..existing_len {
            let chunk = self.packed_vectors[index];
            if chunk.place == source {
                self.packed_vectors.push(vector_ssa::PackedVectorChunk {
                    place: destination,
                    ..chunk
                });
                forwarded = true;
            }
        }
        forwarded
    }

    pub(crate) fn forward_packed_vector_slice(
        &mut self,
        source: PlaceId,
        source_byte_offset: u32,
        byte_width: u32,
        destination: PlaceId,
    ) -> bool {
        let Some(slice_end) = source_byte_offset.checked_add(byte_width) else {
            return false;
        };
        if byte_width == 0 {
            return false;
        }
        let mut matched_chunks = [vector_ssa::PackedVectorChunk {
            place: destination,
            byte_offset: 0,
            byte_width: 0,
            register: VirtualRegisterId(0),
        }; vector_ssa::MAX_VECTOR_CHUNKS];
        let mut matched_count = 0usize;
        for &chunk in &self.packed_vectors {
            if chunk.place != source {
                continue;
            }
            let Some(chunk_end) = chunk.byte_offset.checked_add(chunk.byte_width) else {
                continue;
            };
            if chunk.byte_offset < source_byte_offset || chunk_end > slice_end {
                continue;
            }
            if matched_count >= vector_ssa::MAX_VECTOR_CHUNKS {
                return false;
            }
            matched_chunks[matched_count] = vector_ssa::PackedVectorChunk {
                place: destination,
                byte_offset: chunk.byte_offset - source_byte_offset,
                byte_width: chunk.byte_width,
                register: chunk.register,
            };
            matched_count += 1;
        }
        if matched_count == 0 {
            return false;
        }
        matched_chunks[..matched_count].sort_unstable_by_key(|chunk| chunk.byte_offset);
        let mut covered = 0u32;
        for chunk in &matched_chunks[..matched_count] {
            if chunk.byte_offset != covered {
                return false;
            }
            let Some(next_covered) = covered.checked_add(chunk.byte_width) else {
                return false;
            };
            covered = next_covered;
        }
        if covered != byte_width {
            return false;
        }
        self.packed_vectors
            .extend_from_slice(&matched_chunks[..matched_count]);
        true
    }

    pub(crate) fn slice_words(&self, place: PlaceId) -> Option<[VirtualRegisterId; 2]> {
        self.direct_slices
            .iter()
            .find(|entry| entry.0 == place)
            .map(|entry| entry.1)
    }

    pub(crate) fn push_structural_local_slot(
        &mut self,
        operation: OperationId,
        place: PlaceId,
        byte_size: u32,
        alignment: u16,
    ) -> selected_instructions::LocalStorageSlotId {
        let id = selected_instructions::LocalStorageSlotId::Structural { operation, place };
        let escapes_address = if self.place_facts_sorted {
            let start = self.place_facts.partition_point(|fact| fact.place < place);
            self.place_facts[start..]
                .iter()
                .take_while(|fact| fact.place == place)
                .any(|fact| fact.escapes_address)
        } else {
            self.place_facts
                .iter()
                .any(|fact| fact.place == place && fact.escapes_address)
        };
        let reason = if escapes_address {
            selected_instructions::StackSlotReason::EscapedAddress(place)
        } else {
            selected_instructions::StackSlotReason::NonRegisterAggregate(place)
        };
        self.local_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id,
                byte_size,
                alignment,
                reason,
            });
        id
    }

    pub(crate) fn push_view(&mut self, view: ByteViewHomes) {
        if self
            .views
            .last()
            .is_none_or(|last| last.place <= view.place)
        {
            self.views.push(view);
        } else {
            let insert_index = self
                .views
                .partition_point(|existing| existing.place <= view.place);
            self.views.insert(insert_index, view);
        }
    }

    pub(crate) fn push_element_view(&mut self, view: ElementViewHomes) {
        if self
            .element_views
            .last()
            .is_none_or(|last| last.place <= view.place)
        {
            self.element_views.push(view);
        } else {
            let insert_index = self
                .element_views
                .partition_point(|existing| existing.place <= view.place);
            self.element_views.insert(insert_index, view);
        }
    }

    pub(crate) fn view(&self, place: PlaceId) -> Option<&ByteViewHomes> {
        let start_index = self.views.partition_point(|view| view.place < place);
        self.views
            .get(start_index)
            .filter(|view| view.place == place)
    }

    pub(crate) fn element_view(&self, place: PlaceId) -> Option<&ElementViewHomes> {
        let start_index = self
            .element_views
            .partition_point(|view| view.place < place);
        self.element_views
            .get(start_index)
            .filter(|view| view.place == place)
    }
}

#[track_caller]
pub(crate) fn invalid() -> SelectedInstructionError {
    SelectedInstructionError::custody()
}

pub(crate) fn transport_register(
    builder: &mut Builder<'_>,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    crate::instruction_selection::selection::construction::scalar_graph::structural_case::register(
        builder,
        place,
        byte_offset,
        64,
        false,
    )
}

/// Scale a 64-bit index or count by a constant byte stride or element factor.
///
/// Unit stride returns `index_register` directly; power-of-two strides `2^k`
/// (`1 <= k <= 63`) select `ShiftLeftI64Immediate { shift: k }` instead of
/// materializing the stride and multiplying.
pub(crate) fn scale_by_stride_lazy(
    builder: &mut Builder<'_>,
    place: PlaceId,
    byte_offset: u32,
    index_register: VirtualRegisterId,
    stride: u64,
    pure: bool,
    make_materialize_provenance: impl FnOnce() -> SelectedInstructionProvenance,
    make_scale_provenance: impl FnOnce() -> SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if stride == 1 {
        return Ok(index_register);
    }
    if pure && let Some(existing) = builder.lookup_scaled_index(index_register, stride) {
        return Ok(existing);
    }
    let shift_b = stride.trailing_zeros() as u8;
    let odd = stride >> shift_b;
    if odd == 1 && (1..=63).contains(&shift_b) {
        let scaled = transport_register(builder, place, byte_offset)?;
        builder.emit(
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: shift_b },
            builder.constraints.extend_integer_word,
            &[index_register, scaled],
            make_scale_provenance(),
        )?;
        builder.record_scaled_index(index_register, stride, scaled);
        return Ok(scaled);
    }
    let scaled = transport_register(builder, place, byte_offset)?;
    let stride_register = transport_register(builder, place, byte_offset)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(stride)),
        stride_register,
        make_materialize_provenance(),
    )?;
    builder.emit(
        SelectedInstructionKind::WrappingMultiplyI64,
        builder.constraints.multiply_i64,
        &[index_register, stride_register, scaled],
        make_scale_provenance(),
    )?;
    builder.record_scaled_index(index_register, stride, scaled);
    Ok(scaled)
}

/// Compute `base + index_register * stride`, folding power-of-two shifts
/// directly into a single `AddShiftedLeftI64` instruction when supported by
/// the target ISA.
pub(crate) fn add_scaled_stride_lazy(
    builder: &mut Builder<'_>,
    place: PlaceId,
    byte_offset: u32,
    base: VirtualRegisterId,
    index_register: VirtualRegisterId,
    stride: u64,
    pure: bool,
    make_materialize_provenance: impl FnOnce() -> SelectedInstructionProvenance,
    make_scale_provenance: impl FnOnce() -> SelectedInstructionProvenance,
    make_join_provenance: impl FnOnce() -> SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if pure && let Some(existing) = builder.lookup_scaled_address(base, index_register, stride) {
        return Ok(existing);
    }
    let max_shift = builder.max_add_shifted_left();
    let shift_b = stride.trailing_zeros() as u8;
    let odd = stride >> shift_b;
    if odd == 1 && (1..=max_shift).contains(&shift_b) {
        let joined = transport_register(builder, place, byte_offset)?;
        builder.emit_add_shifted_left_i64(
            base,
            index_register,
            shift_b,
            joined,
            make_join_provenance(),
        )?;
        builder.record_scaled_address(base, index_register, stride, joined);
        return Ok(joined);
    }
    let scaled = scale_by_stride_lazy(
        builder,
        place,
        byte_offset,
        index_register,
        stride,
        pure,
        make_materialize_provenance,
        make_scale_provenance,
    )?;
    if pure && let Some(existing) = builder.lookup_indexed_address(base, scaled) {
        return Ok(existing);
    }
    let joined = transport_register(builder, place, byte_offset)?;
    builder.emit_byte_view_address(base, scaled, joined, make_join_provenance())?;
    builder.record_indexed_address(base, scaled, joined);
    builder.record_scaled_address(base, index_register, stride, joined);
    Ok(joined)
}

pub(crate) fn scaled_element_index(
    builder: &mut Builder<'_>,
    place: PlaceId,
    active_view: Option<
        crate::instruction_selection::selection::element_view_homes::ElementViewHomes,
    >,
    stride: u32,
    index_register: VirtualRegisterId,
    index: ValueId,
    length: ValueId,
    obligation: ObligationId,
    accepted_fact: AcceptedObligationFactIdentity,
    row: &LegalizedScalarInstruction,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let scaled_index = if stride == 1 {
        index_register
    } else {
        scale_by_stride_lazy(
            builder,
            place,
            0,
            index_register,
            u64::from(stride),
            true,
            || obligation_provenance(row, &[index, length], &[obligation]),
            || obligation_provenance(row, &[index, length], &[obligation]),
        )?
    };
    let physical_index = if let Some(view) = active_view {
        let offset = transport_register(builder, place, 0)?;
        builder.emit(
            SelectedInstructionKind::ExactAddI64 {
                obligation,
                accepted_fact,
            },
            builder.constraints.add_i64,
            &[view.byte_offset, scaled_index, offset],
            obligation_provenance(row, &[index, length, view.root_length], &[obligation]),
        )?;
        offset
    } else {
        scaled_index
    };
    Ok(physical_index)
}

pub(crate) fn place_pointer(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if row.invocation_work().is_empty()
        && let Some(input) = builder
            .transport
            .pointers
            .iter()
            .find(|(source, _)| *source == place)
            .map(|(_, pointer)| *pointer)
    {
        if byte_offset == 0 {
            return Ok(input);
        }
        if let Some(existing) = builder.lookup_offset_address(input, byte_offset) {
            return Ok(existing);
        }
    }
    let provenance = builder.invocation_provenance(row.invocation_site());
    place_pointer_at_site(builder, provenance, place, byte_offset)
}

pub(crate) fn place_pointer_at_site(
    builder: &mut Builder<'_>,
    provenance: SelectedInstructionProvenance,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let incoming = builder
        .transport
        .pointers
        .iter()
        .find(|(source, _)| *source == place)
        .map(|(_, pointer)| *pointer);
    let input = if let Some(pointer) = incoming {
        pointer
    } else {
        let mut homes = builder
            .transport
            .local_slots
            .iter()
            .filter(|home| home.id.structural_place() == Some(place));
        let home = homes
            .next()
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "address transport has neither an incoming pointer nor a local aggregate home",
                )
            })?
            .clone();
        if homes.next().is_some() {
            return Err(invalid());
        }
        let pointer = transport_register(builder, place, 0)?;
        let origin = match (
            provenance.operations.as_slice(),
            provenance.edges.as_slice(),
        ) {
            ([operation], []) => {
                selected_instructions::SelectedMemoryAccessOrigin::Operation(*operation)
            }
            ([], [edge]) => selected_instructions::SelectedMemoryAccessOrigin::Edge(*edge),
            _ => return Err(invalid()),
        };
        memory_at_origin(
            builder,
            origin,
            place,
            0,
            home.byte_size,
            SelectedMemoryAccessRole::AddressLocal { slot: home.id },
        )?;
        builder.emit_local_frame_address(home.id, pointer, provenance.clone())?;
        pointer
    };
    if byte_offset == 0 && provenance.as_data().work.is_empty() {
        return Ok(input);
    }
    if byte_offset != 0
        && provenance.as_data().work.is_empty()
        && let Some(cached) = builder.lookup_offset_address(input, byte_offset)
    {
        return Ok(cached);
    }
    let output = transport_register(builder, place, byte_offset)?;
    let address = transport_at_byte_offset(builder, input, output, byte_offset, provenance)?;
    if byte_offset != 0 {
        builder.record_offset_address(input, byte_offset, address);
    }
    Ok(address)
}

pub(crate) fn view_element_pointer(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let input = runtime_address::projection_base(source, builder, row, place, byte_offset)?
        .ok_or_else(|| invalid())?;
    let work_is_empty = row.invocation_work().is_empty();
    if byte_offset == 0 && work_is_empty {
        return Ok(input);
    }
    if byte_offset != 0
        && work_is_empty
        && let Some(existing) = builder.lookup_offset_address(input, byte_offset)
    {
        return Ok(existing);
    }
    let provenance = builder.invocation_provenance(row.invocation_site());
    let output = transport_register(builder, place, byte_offset)?;
    let address = transport_at_byte_offset(builder, input, output, byte_offset, provenance)?;
    if byte_offset != 0 {
        builder.record_offset_address(input, byte_offset, address);
    }
    Ok(address)
}

pub(crate) fn operation(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: SelectedBlockId,
    block_start: usize,
    row: &LegalizedScalarInstruction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    immediate_constants: &crate::instruction_selection::selection::construction::scalar_graph::arithmetic::integer_arithmetic::ImmediateConstants<'_>,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    use crate::instruction_selection::selection::scalar_graph::{normalized_foreign, unit_call};
    use LegalizedScalarInstructionKind as Kind;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &row.kind {
        Kind::InstallStaticInterrupt { .. } => {
            interrupt_installation::emit(function, source, row, builder)?
        }
        Kind::IeeeFloatClassify { .. } => ieee_float_classify::establish(source, builder, row)?,
        Kind::EstablishByteSequenceConcatenation { .. } => {
            byte_concatenation::establish(source, builder, row)?
        }
        Kind::StructuralByteSequenceFieldByteStore { .. } => {
            byte_field_store::replace_byte(source, builder, row)?
        }
        Kind::ByteSequenceStore { .. } | Kind::StructuralByteSequenceFieldStore { .. } => {
            byte_field_store::replace(source, builder, row)?
        }
        Kind::StructuralByteViewFieldStore { .. } => {
            byte_view_field_store::replace(source, builder, row)?
        }
        Kind::ByteSequenceWrite { .. } => {
            byte_views::write(source, builder, row, immediate_constants)?
        }
        Kind::ElementViewWrite { .. } => element_view_write::write(source, builder, row)?,
        Kind::EstablishPrimitiveLocal { .. } | Kind::PrimitiveLocalStore { .. } => {
            primitive_locals::write(source, row, builder)?
        }
        Kind::EstablishRecord { .. } => record::establish(source, row, builder)?,
        Kind::StaticInterrupt { .. } => static_interrupts::emit(source, row, builder)?,
        Kind::AccessLifecycle { .. } => access_lifecycles::emit(source, row, builder)?,
        Kind::EstablishCase { .. } => scalar_case::establish(source, row, builder)?,
        Kind::StructuralLeafCopy { .. } => leaf_copy::copy(source, row, builder)?,
        Kind::StoreStructuralField { .. } => leaf_copy::reseat(source, row, builder)?,
        Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. } => packed_integer::emit(source, row, builder)?,
        Kind::EstablishStructuralArray { .. } => structural_array::establish(source, row, builder)?,
        Kind::EstablishScalarArray { .. } => scalar_array::establish(source, row, builder)?,
        Kind::EstablishZeroedStructural { .. } => zeroed::establish(source, row, builder)?,
        Kind::EstablishStructuralLocal { .. } => structural_local::establish(source, row, builder)?,
        Kind::StructuralScalarFieldStore { .. } | Kind::WriteOnlyPrimitiveStore { .. } => {
            scalar_store::emit(source, row, builder)?
        }
        Kind::EstablishActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. } => activation_storage::emit(source, builder, row)?,
        Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. } => core_resident::emit(builder, row)?,
        Kind::EstablishNativeCodeLayout { .. } => {
            native_code_layout::establish(source, builder, row)?
        }
        Kind::EstablishByteSequenceLiteral { .. } => literals::establish(builder, row)?,
        Kind::ByteSequenceSubslice { .. } | Kind::ElementViewSubslice { .. } => {
            subslice::create(source, builder, row)?
        }
        Kind::EstablishElementView { .. } => {
            element_establishment::establish(source, builder, row)?
        }
        Kind::BorrowAt { .. } => reference::borrow_at(source, row, builder)?,
        Kind::UpgradeMutability { result, .. }
            if source
                .geometry()
                .declaration(result.structural_type)
                .is_ok_and(|ty| ty.shape.is_view_descriptor()) =>
        {
            descriptor_operands::upgrade(source, builder, row)?
        }
        Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishAccessReference { .. } => reference::establish(source, row, builder)?,
        Kind::ElementViewFixedArray { .. } => {
            reference::establish_view_window(source, row, builder)?
        }
        Kind::NormalizedForeignCall(_) => {
            normalized_foreign::emit(function, source, row, environment, builder)?
        }
        Kind::ReleaseReference { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::EstablishTrivialAffineLocal { .. } => {
            if row.result.is_some() {
                return Err(invalid());
            }
        }
        Kind::BoundarySettlement(settlement) => {
            if row.result.is_some()
                || row.operation != settlement.operation
                || row.effect != settlement.effect
                || row.ownership.as_ref() != settlement.ownership.as_slice()
                || row.work.as_ref() != settlement.work.as_slice()
            {
                return Err(invalid());
            }
            let instruction_index = builder
                .instructions
                .len()
                .checked_sub(block_start)
                .ok_or_else(|| invalid())?;
            builder
                .transport
                .settlements
                .push(SelectedBoundarySettlement {
                    block,
                    instruction_index: instruction_index.try_into().map_err(|_| invalid())?,
                    settlement:
                        selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(
                            settlement.clone(),
                        ),
                });
        }
        _ if row.result.is_some() => return Ok(false),
        Kind::Call(_) => unit_call::emit(function, source, row, environment, builder)?,
        _ => return Err(invalid()),
    }
    Ok(true)
}

pub(crate) fn provenance(
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
) -> SelectedInstructionProvenance {
    invocation_provenance(row)
}

#[inline]
pub(crate) fn provenance_for(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
) -> SelectedInstructionProvenance {
    builder.invocation_provenance(row.invocation_site())
}

pub(crate) fn operation_provenance(
    row: &LegalizedScalarInstruction,
    values: Vec<ValueId>,
) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![row.operation],
            values,
            work: row.work.to_vec(),
            ..Default::default()
        },
    )
}

pub(crate) fn obligation_provenance(
    row: &LegalizedScalarInstruction,
    values: &[ValueId],
    obligations: &[ObligationId],
) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![row.operation],
            values: values.to_vec(),
            obligations: obligations.to_vec(),
            ..Default::default()
        },
    )
}
/// Store the scalar's exact byte extent, including unrounded three- through seven-byte words.
pub(in crate::instruction_selection::selection::structural) fn store_scalar_to_place(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    offset: u32,
    width: u8,
    value: ValueId,
    register: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    if width.is_power_of_two() {
        return record::store(
            builder,
            row,
            place,
            pointer,
            offset,
            width,
            register,
            vec![value],
            Vec::new(),
        );
    }
    fragmented_scalar::store_container(
        builder,
        row,
        fragmented_scalar::StorageTarget::place(place, pointer, &[]),
        offset,
        u32::from(width),
        register,
        Some(value),
    )
}

#[inline]
pub(crate) fn admits_memory_displacement(
    builder: &Builder<'_>,
    byte_offset: u32,
    byte_size: u32,
) -> bool {
    if matches!(byte_size, 16 | 32 | 64) {
        builder
            .environment
            .admits_packed_vector_displacement(byte_offset, byte_size)
    } else {
        builder
            .environment
            .admits_pointer_displacement(byte_offset, byte_size)
    }
}

pub(crate) fn memory_pointer(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    pointer: VirtualRegisterId,
    byte_offset: u32,
    byte_size: u32,
) -> Result<(VirtualRegisterId, u32), SelectedInstructionError> {
    if admits_memory_displacement(builder, byte_offset, byte_size) {
        return Ok((pointer, byte_offset));
    }
    if row.invocation_work().is_empty()
        && let Some(existing) = builder.lookup_offset_address(pointer, byte_offset)
    {
        return Ok((existing, 0));
    }
    let address = transport_register(builder, place, byte_offset)?;
    let provenance = builder.invocation_provenance(row.invocation_site());
    builder.emit_address_offset(byte_offset, pointer, address, provenance)?;
    builder.record_offset_address(pointer, byte_offset, address);
    Ok((address, 0))
}

pub(crate) fn displaced_memory_pointer(
    builder: &mut Builder<'_>,
    place: PlaceId,
    pointer: VirtualRegisterId,
    byte_offset: u32,
    byte_size: u32,
    provenance: SelectedInstructionProvenance,
) -> Result<(VirtualRegisterId, u32), SelectedInstructionError> {
    if admits_memory_displacement(builder, byte_offset, byte_size) {
        return Ok((pointer, byte_offset));
    }
    if provenance.as_data().work.is_empty()
        && let Some(existing) = builder.lookup_offset_address(pointer, byte_offset)
    {
        return Ok((existing, 0));
    }
    let address = transport_register(builder, place, byte_offset)?;
    builder.emit_address_offset(byte_offset, pointer, address, provenance)?;
    builder.record_offset_address(pointer, byte_offset, address);
    Ok((address, 0))
}

pub(crate) fn memory(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    memory_at_origin(
        builder,
        invocation_memory_origin(row),
        place,
        byte_offset,
        byte_count,
        role,
    )
}

pub(crate) fn memory_at_origin(
    builder: &mut Builder<'_>,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    builder.transport.memory.push(SelectedMemoryAccess {
        instruction: SelectedInstructionId(
            builder
                .instructions
                .len()
                .try_into()
                .map_err(|_| invalid())?,
        ),
        origin,
        place,
        byte_offset,
        byte_count,
        role,
    });
    Ok(())
}

pub(crate) fn transport_at_byte_offset(
    builder: &mut Builder<'_>,
    input: VirtualRegisterId,
    output: VirtualRegisterId,
    byte_offset: u32,
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    builder.emit(
        if byte_offset == 0 {
            SelectedInstructionKind::CopyI64
        } else {
            SelectedInstructionKind::AddressOffset { byte_offset }
        },
        if byte_offset == 0 {
            builder.constraints.copy_i64
        } else {
            builder
                .constraints
                .address_offset
                .ok_or_else(|| invalid())?
        },
        &[input, output],
        provenance,
    )?;
    Ok(output)
}

pub(crate) fn storage_address(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    primitive_locals::address(source, builder, row)
}
