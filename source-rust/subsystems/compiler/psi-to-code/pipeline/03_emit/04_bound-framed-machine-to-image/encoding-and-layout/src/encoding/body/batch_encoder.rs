// Tier 4 kind-bucketed SoA collector, L1d-tiled 16-wide SIMD batch encoder,
// direct per-worker footprint cache, and parallel worker merger for Native 07.
//
// Each worker traverses its function slice once, validating frame addresses and
// per-row contracts, binning homogeneous x86-64 instruction families into
// fixed-capacity L1d-resident SoA tiles (`TILE_CAPACITY = 1024`), and flushing
// tiles through 16-wide SIMD batch encoders + 16-wide SIMD declared-size checks.
// Remaining target/call/cold instructions route directly to `row_encoding`.
// After encoding, worker row remapping and byte/address buffer assembly run in
// parallel across workers with per-worker count reduction.

use super::row_encoding::{self, ControlFormTable, RowEncodingInputs, RowEncodingScratch};
use encoding_admission::{OptimizedSelectedFormEncodingError as Error, frame_address};
use isa_x86_64::simd_batch::{
    BATCH_EFFECTS_TEMPLATE_COUNT, BatchEffectsTemplate, FrameNarrowForm, OrdinaryMemNarrowForm,
    canonical_batch_effects, canonical_gpr64_code, canonical_xmm0_view_id, canonical_xmm128_code,
    encode_compare_imm_batch, encode_compare_reg_batch, encode_compare_zero_batch,
    encode_copy_bytes_batch, encode_copy_i64_batch, encode_frame_narrow_batch,
    encode_frame_packed128_batch, encode_frame64_batch, encode_image_address_batch,
    encode_materialize_i64_imm_batch, encode_materialize_i64_zero_batch,
    encode_ordinary_mem_narrow_batch, encode_ordinary_mem64_batch, encode_return_batch,
    validate_declared_sizes_batch,
};
use machine_code::{
    DeferredControlEncodingReason, ImageAddressFields, ResolvedPhysicalAddress,
    SelectedFormDecodedFootprintHandle, SelectedFormEncodedByteSpan, SelectedFormEncodedRowStore,
    SelectedFormEncoding, SelectedFormEncodingCounts, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormImageAddressFixup, SelectedFormMachineDisposition,
    TargetFrameLayoutPlan,
};
use post_allocation_machine::{
    PhysicalAddressOperation, PostAllocationMachineFunction, PostAllocationMachineInstruction,
    PostAllocationMachinePlan,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, MachineAlternative,
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineSizeKnowledge,
    SelectedFunction, SelectedFunctions, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind as Kind, terminator_instruction,
};
use semantic_vocabulary::IntegerValue;
use std::sync::Arc;
use target::{Architecture, NativeTarget};
use worker_budget::prelude::*;

const TILE_CAPACITY: usize = 1024;

#[inline(always)]
fn size_bounds(knowledge: MachineSizeKnowledge) -> (u16, u16) {
    match knowledge {
        MachineSizeKnowledge::ExactBytes(expected) => (expected, expected),
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes,
        } => (minimum_bytes, maximum_bytes.unwrap_or(u16::MAX)),
    }
}

#[inline(always)]
fn record_row_count(
    counts: &mut SelectedFormEncodingCounts,
    state: &SelectedFormEncodingState,
) -> Result<(), Error> {
    let target = match state {
        SelectedFormEncodingState::Encoded => &mut counts.ordinary_encoded,
        SelectedFormEncodingState::DeferredControl { .. } => &mut counts.ordinary_deferred_control,
        SelectedFormEncodingState::UnresolvedInternalMachineCall { .. } => {
            counts.ordinary_encoded_call_templates = counts
                .ordinary_encoded_call_templates
                .checked_add(1)
                .ok_or(Error::CountOverflow)?;
            counts.ordinary_deferred_internal_control = counts
                .ordinary_deferred_internal_control
                .checked_add(1)
                .ok_or(Error::CountOverflow)?;
            &mut counts.ordinary_internal_fixups
        }
        SelectedFormEncodingState::UnresolvedNormalizedForeignCall { .. } => {
            counts.ordinary_encoded_call_templates = counts
                .ordinary_encoded_call_templates
                .checked_add(1)
                .ok_or(Error::CountOverflow)?;
            &mut counts.ordinary_normalized_foreign_import_fixups
        }
        SelectedFormEncodingState::UnresolvedImageAddress { .. } => {
            &mut counts.ordinary_image_address_fixups
        }
    };
    *target = target.checked_add(1).ok_or(Error::CountOverflow)?;
    Ok(())
}

#[inline(always)]
pub(crate) fn add_counts(
    left: SelectedFormEncodingCounts,
    right: SelectedFormEncodingCounts,
) -> Result<SelectedFormEncodingCounts, Error> {
    Ok(SelectedFormEncodingCounts {
        ordinary_encoded: left
            .ordinary_encoded
            .checked_add(right.ordinary_encoded)
            .ok_or(Error::CountOverflow)?,
        ordinary_deferred_control: left
            .ordinary_deferred_control
            .checked_add(right.ordinary_deferred_control)
            .ok_or(Error::CountOverflow)?,
        ordinary_encoded_call_templates: left
            .ordinary_encoded_call_templates
            .checked_add(right.ordinary_encoded_call_templates)
            .ok_or(Error::CountOverflow)?,
        ordinary_deferred_internal_control: left
            .ordinary_deferred_internal_control
            .checked_add(right.ordinary_deferred_internal_control)
            .ok_or(Error::CountOverflow)?,
        ordinary_internal_fixups: left
            .ordinary_internal_fixups
            .checked_add(right.ordinary_internal_fixups)
            .ok_or(Error::CountOverflow)?,
        ordinary_normalized_foreign_import_fixups: left
            .ordinary_normalized_foreign_import_fixups
            .checked_add(right.ordinary_normalized_foreign_import_fixups)
            .ok_or(Error::CountOverflow)?,
        ordinary_image_address_fixups: left
            .ordinary_image_address_fixups
            .checked_add(right.ordinary_image_address_fixups)
            .ok_or(Error::CountOverflow)?,
    })
}

/// Validates that `machine.alternative.encoded` equals the canonical template
/// effects, caching the validated immutable `Arc<MachineAlternative>` pointer
/// per worker so repeated instructions from the shared catalog validate in 1
/// pointer compare while any mutated/custom alternative runs full structural
/// comparison.
struct ValidatedTemplatePointers {
    verified: [usize; BATCH_EFFECTS_TEMPLATE_COUNT],
}

impl ValidatedTemplatePointers {
    fn new() -> Self {
        Self {
            verified: [0usize; BATCH_EFFECTS_TEMPLATE_COUNT],
        }
    }

    #[inline(always)]
    fn verify(
        &mut self,
        template: BatchEffectsTemplate,
        alternative: &Arc<MachineAlternative>,
        mismatch_error: Error,
    ) -> Result<(), Error> {
        let slot = template as usize;
        let ptr_addr = Arc::as_ptr(alternative) as usize;
        if self.verified[slot] == ptr_addr {
            return Ok(());
        }
        if canonical_batch_effects(template) != &alternative.encoded {
            return Err(mismatch_error);
        }
        self.verified[slot] = ptr_addr;
        Ok(())
    }
}

/// Per-worker O(1) direct-indexed footprint handle cache eliminating repeated
/// FNV hashing and deep `MachineEncodedEffects` equality checks across >1M rows.
struct WorkerFootprintCache {
    return_handle: Option<SelectedFormDecodedFootprintHandle>,
    one_reg: [[Option<SelectedFormDecodedFootprintHandle>; 16]; BATCH_EFFECTS_TEMPLATE_COUNT],
    two_reg: [Option<Box<[[Option<SelectedFormDecodedFootprintHandle>; 16]; 16]>>;
        BATCH_EFFECTS_TEMPLATE_COUNT],
}

impl WorkerFootprintCache {
    fn new() -> Self {
        Self {
            return_handle: None,
            one_reg: [[None; 16]; BATCH_EFFECTS_TEMPLATE_COUNT],
            two_reg: std::array::from_fn(|_| None),
        }
    }

    #[inline(always)]
    fn get_or_intern_zero_reg(
        &mut self,
        store: &mut SelectedFormEncodedRowStore,
    ) -> SelectedFormDecodedFootprintHandle {
        if let Some(handle) = self.return_handle {
            return handle;
        }
        let handle = store.intern_footprint_parts(
            &[],
            &[],
            canonical_batch_effects(BatchEffectsTemplate::Return),
        );
        self.return_handle = Some(handle);
        handle
    }

    #[inline(always)]
    fn get_or_intern_one_reg(
        &mut self,
        store: &mut SelectedFormEncodedRowStore,
        template: BatchEffectsTemplate,
        reg_code: u8,
        view_id: RegisterViewId,
        is_read: bool,
    ) -> SelectedFormDecodedFootprintHandle {
        let slot = template as usize;
        let lane = usize::from(reg_code);
        if let Some(handle) = self.one_reg[slot][lane] {
            return handle;
        }
        let effects = canonical_batch_effects(template);
        let handle = if is_read {
            store.intern_footprint_parts(&[view_id], &[], effects)
        } else {
            store.intern_footprint_parts(&[], &[view_id], effects)
        };
        self.one_reg[slot][lane] = Some(handle);
        handle
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn get_or_intern_two_reg(
        &mut self,
        store: &mut SelectedFormEncodedRowStore,
        template: BatchEffectsTemplate,
        code0: u8,
        code1: u8,
        view0: RegisterViewId,
        view1: RegisterViewId,
        reads_mode: TwoRegAccessMode,
    ) -> SelectedFormDecodedFootprintHandle {
        let slot = template as usize;
        let table = self.two_reg[slot].get_or_insert_with(|| Box::new([[None; 16]; 16]));
        let lane0 = usize::from(code0);
        let lane1 = usize::from(code1);
        if let Some(handle) = table[lane0][lane1] {
            return handle;
        }
        let effects = canonical_batch_effects(template);
        let handle = match reads_mode {
            TwoRegAccessMode::Read0Write1 => {
                store.intern_footprint_parts(&[view0], &[view1], effects)
            }
            TwoRegAccessMode::Read0Read1 => {
                store.intern_footprint_parts(&[view0, view1], &[], effects)
            }
            TwoRegAccessMode::Write0Write1 => {
                store.intern_footprint_parts(&[], &[view0, view1], effects)
            }
        };
        table[lane0][lane1] = Some(handle);
        handle
    }
}

#[derive(Clone, Copy)]
enum TwoRegAccessMode {
    Read0Write1,
    Read0Read1,
    Write0Write1,
}

// --- Homogeneous L1d-resident SoA tiles ---

struct RegPairTile {
    row_indices: Vec<u32>,
    reg0: Vec<u8>,
    reg1: Vec<u8>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl RegPairTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            reg0: Vec::with_capacity(TILE_CAPACITY),
            reg1: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    fn push(
        &mut self,
        row_index: u32,
        reg0: u8,
        reg1: u8,
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.reg0.push(reg0);
        self.reg1.push(reg1);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.reg0.clear();
        self.reg1.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct SingleRegTile {
    row_indices: Vec<u32>,
    reg0: Vec<u8>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl SingleRegTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            reg0: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    fn push(
        &mut self,
        row_index: u32,
        reg0: u8,
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.reg0.push(reg0);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.reg0.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct RegDispTile {
    row_indices: Vec<u32>,
    reg0: Vec<u8>,
    displacements: Vec<i32>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl RegDispTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            reg0: Vec::with_capacity(TILE_CAPACITY),
            displacements: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    fn push(
        &mut self,
        row_index: u32,
        reg0: u8,
        displacement: i32,
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.reg0.push(reg0);
        self.displacements.push(displacement);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.reg0.clear();
        self.displacements.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct RegImm64Tile {
    row_indices: Vec<u32>,
    reg0: Vec<u8>,
    immediates: Vec<u64>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl RegImm64Tile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            reg0: Vec::with_capacity(TILE_CAPACITY),
            immediates: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    fn push(
        &mut self,
        row_index: u32,
        reg0: u8,
        immediate: u64,
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.reg0.push(reg0);
        self.immediates.push(immediate);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.reg0.clear();
        self.immediates.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct MemTile {
    row_indices: Vec<u32>,
    base_codes: Vec<u8>,
    reg_codes: Vec<u8>,
    displacements: Vec<i32>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl MemTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            base_codes: Vec::with_capacity(TILE_CAPACITY),
            reg_codes: Vec::with_capacity(TILE_CAPACITY),
            displacements: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn push(
        &mut self,
        row_index: u32,
        base_code: u8,
        reg_code: u8,
        displacement: i32,
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.base_codes.push(base_code);
        self.reg_codes.push(reg_code);
        self.displacements.push(displacement);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.base_codes.clear();
        self.reg_codes.clear();
        self.displacements.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct CopyBytesTile {
    row_indices: Vec<u32>,
    source_codes: Vec<u8>,
    destination_codes: Vec<u8>,
    count_codes: Vec<u8>,
    cursor_codes: Vec<u8>,
    scratch_codes: Vec<u8>,
    handles: Vec<SelectedFormDecodedFootprintHandle>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl CopyBytesTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            source_codes: Vec::with_capacity(TILE_CAPACITY),
            destination_codes: Vec::with_capacity(TILE_CAPACITY),
            count_codes: Vec::with_capacity(TILE_CAPACITY),
            cursor_codes: Vec::with_capacity(TILE_CAPACITY),
            scratch_codes: Vec::with_capacity(TILE_CAPACITY),
            handles: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn push(
        &mut self,
        row_index: u32,
        regs: [u8; 5],
        handle: SelectedFormDecodedFootprintHandle,
        min_size: u16,
        max_size: u16,
    ) {
        self.row_indices.push(row_index);
        self.source_codes.push(regs[0]);
        self.destination_codes.push(regs[1]);
        self.count_codes.push(regs[2]);
        self.cursor_codes.push(regs[3]);
        self.scratch_codes.push(regs[4]);
        self.handles.push(handle);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.source_codes.clear();
        self.destination_codes.clear();
        self.count_codes.clear();
        self.cursor_codes.clear();
        self.scratch_codes.clear();
        self.handles.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

struct ReturnTile {
    row_indices: Vec<u32>,
    min_sizes: Vec<u16>,
    max_sizes: Vec<u16>,
}

impl ReturnTile {
    fn new() -> Self {
        Self {
            row_indices: Vec::with_capacity(TILE_CAPACITY),
            min_sizes: Vec::with_capacity(TILE_CAPACITY),
            max_sizes: Vec::with_capacity(TILE_CAPACITY),
        }
    }

    #[inline(always)]
    fn push(&mut self, row_index: u32, min_size: u16, max_size: u16) {
        self.row_indices.push(row_index);
        self.min_sizes.push(min_size);
        self.max_sizes.push(max_size);
    }

    #[inline(always)]
    fn is_full(&self) -> bool {
        self.row_indices.len() >= TILE_CAPACITY
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.row_indices.clear();
        self.min_sizes.clear();
        self.max_sizes.clear();
    }
}

pub(crate) struct WorkerBatchState {
    rows: Vec<SelectedFormEncodingRow>,
    encoded: SelectedFormEncodedRowStore,
    counts: SelectedFormEncodingCounts,
    control_forms: ControlFormTable,
    x86_64_scratch: isa_x86_64::X86_64SelectedFormScratch,
    slot_table: frame_address::FunctionSlotTable,
    validated_templates: ValidatedTemplatePointers,
    footprints: WorkerFootprintCache,
    // Recycled output span scratch for SIMD flushes (L1d-resident: 1024 * 6 bytes).
    scratch_offsets: Vec<u32>,
    scratch_lengths: Vec<u16>,
    // Homogeneous x86-64 kind buckets:
    copy_i64: RegPairTile,
    frame_address: RegDispTile,
    load64_frame: RegDispTile,
    store64_frame: RegDispTile,
    packed_load128_frame: RegDispTile,
    packed_store128_frame: RegDispTile,
    frame_narrow: [RegDispTile; 6],
    materialize_imm: RegImm64Tile,
    materialize_zero: SingleRegTile,
    load64_mem: MemTile,
    store64_mem: MemTile,
    address_offset_mem: MemTile,
    mem_narrow: [MemTile; 6],
    compare_zero: SingleRegTile,
    compare_reg: RegPairTile,
    compare_imm: RegDispTile,
    image_address: SingleRegTile,
    returns: ReturnTile,
    copy_bytes: CopyBytesTile,
    vector_copy_bytes: CopyBytesTile,
}

impl WorkerBatchState {
    pub(crate) fn new(capacity: usize) -> Self {
        Self {
            rows: Vec::with_capacity(capacity),
            encoded: SelectedFormEncodedRowStore::with_row_capacity(capacity),
            counts: SelectedFormEncodingCounts::default(),
            control_forms: ControlFormTable::new(),
            x86_64_scratch: isa_x86_64::X86_64SelectedFormScratch::new(),
            slot_table: frame_address::FunctionSlotTable::new(),
            validated_templates: ValidatedTemplatePointers::new(),
            footprints: WorkerFootprintCache::new(),
            scratch_offsets: vec![0u32; TILE_CAPACITY],
            scratch_lengths: vec![0u16; TILE_CAPACITY],
            copy_i64: RegPairTile::new(),
            frame_address: RegDispTile::new(),
            load64_frame: RegDispTile::new(),
            store64_frame: RegDispTile::new(),
            packed_load128_frame: RegDispTile::new(),
            packed_store128_frame: RegDispTile::new(),
            frame_narrow: std::array::from_fn(|_| RegDispTile::new()),
            materialize_imm: RegImm64Tile::new(),
            materialize_zero: SingleRegTile::new(),
            load64_mem: MemTile::new(),
            store64_mem: MemTile::new(),
            address_offset_mem: MemTile::new(),
            mem_narrow: std::array::from_fn(|_| MemTile::new()),
            compare_zero: SingleRegTile::new(),
            compare_reg: RegPairTile::new(),
            compare_imm: RegDispTile::new(),
            image_address: SingleRegTile::new(),
            returns: ReturnTile::new(),
            copy_bytes: CopyBytesTile::new(),
            vector_copy_bytes: CopyBytesTile::new(),
        }
    }

    #[inline(always)]
    fn finalize_spans(
        rows: &mut [SelectedFormEncodingRow],
        row_indices: &[u32],
        handles: &[SelectedFormDecodedFootprintHandle],
        min_sizes: &[u16],
        max_sizes: &[u16],
        offsets: &[u32],
        lengths: &[u16],
    ) -> Result<(), Error> {
        if let Some(bad_lane) = validate_declared_sizes_batch(lengths, min_sizes, max_sizes) {
            let bad_instruction = rows[row_indices[bad_lane] as usize].instruction;
            return Err(Error::SizeDeclarationMismatch(bad_instruction));
        }
        for lane in 0..row_indices.len() {
            let row = &mut rows[row_indices[lane] as usize];
            row.code = SelectedFormEncodedByteSpan {
                offset: offsets[lane],
                byte_count: u32::from(lengths[lane]),
            };
            row.footprint = handles[lane];
        }
        Ok(())
    }

    fn flush_copy_i64(&mut self) -> Result<(), Error> {
        let count = self.copy_i64.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_copy_i64_batch(
            &self.copy_i64.reg0,
            &self.copy_i64.reg1,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.copy_i64.row_indices,
            &self.copy_i64.handles,
            &self.copy_i64.min_sizes,
            &self.copy_i64.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.copy_i64.clear();
        Ok(())
    }

    fn flush_frame64_tile(
        tile: &mut RegDispTile,
        opcode: u8,
        rows: &mut [SelectedFormEncodingRow],
        encoded: &mut SelectedFormEncodedRowStore,
        scratch_offsets: &mut [u32],
        scratch_lengths: &mut [u16],
    ) -> Result<(), Error> {
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_frame64_batch(
            opcode,
            &tile.reg0,
            &tile.displacements,
            encoded.bytes_buffer_mut(),
            &mut scratch_offsets[..count],
            &mut scratch_lengths[..count],
        );
        Self::finalize_spans(
            rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &scratch_offsets[..count],
            &scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_packed128_tile(
        tile: &mut RegDispTile,
        is_load: bool,
        rows: &mut [SelectedFormEncodingRow],
        encoded: &mut SelectedFormEncodedRowStore,
        scratch_offsets: &mut [u32],
        scratch_lengths: &mut [u16],
    ) -> Result<(), Error> {
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_frame_packed128_batch(
            is_load,
            &tile.reg0,
            &tile.displacements,
            encoded.bytes_buffer_mut(),
            &mut scratch_offsets[..count],
            &mut scratch_lengths[..count],
        );
        Self::finalize_spans(
            rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &scratch_offsets[..count],
            &scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_frame_narrow(&mut self, form: FrameNarrowForm) -> Result<(), Error> {
        let tile = &mut self.frame_narrow[form as usize];
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_frame_narrow_batch(
            form,
            &tile.reg0,
            &tile.displacements,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_materialize_imm(&mut self) -> Result<(), Error> {
        let count = self.materialize_imm.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_materialize_i64_imm_batch(
            &self.materialize_imm.reg0,
            &self.materialize_imm.immediates,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.materialize_imm.row_indices,
            &self.materialize_imm.handles,
            &self.materialize_imm.min_sizes,
            &self.materialize_imm.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.materialize_imm.clear();
        Ok(())
    }

    fn flush_materialize_zero(&mut self) -> Result<(), Error> {
        let count = self.materialize_zero.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_materialize_i64_zero_batch(
            &self.materialize_zero.reg0,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.materialize_zero.row_indices,
            &self.materialize_zero.handles,
            &self.materialize_zero.min_sizes,
            &self.materialize_zero.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.materialize_zero.clear();
        Ok(())
    }

    fn flush_mem64_tile(
        tile: &mut MemTile,
        opcode: u8,
        rows: &mut [SelectedFormEncodingRow],
        encoded: &mut SelectedFormEncodedRowStore,
        scratch_offsets: &mut [u32],
        scratch_lengths: &mut [u16],
    ) -> Result<(), Error> {
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_ordinary_mem64_batch(
            opcode,
            &tile.base_codes,
            &tile.reg_codes,
            &tile.displacements,
            encoded.bytes_buffer_mut(),
            &mut scratch_offsets[..count],
            &mut scratch_lengths[..count],
        );
        Self::finalize_spans(
            rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &scratch_offsets[..count],
            &scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_mem_narrow(&mut self, form: OrdinaryMemNarrowForm) -> Result<(), Error> {
        let tile = &mut self.mem_narrow[form as usize];
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_ordinary_mem_narrow_batch(
            form,
            &tile.base_codes,
            &tile.reg_codes,
            &tile.displacements,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_compare_zero(&mut self) -> Result<(), Error> {
        let count = self.compare_zero.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_compare_zero_batch(
            &self.compare_zero.reg0,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.compare_zero.row_indices,
            &self.compare_zero.handles,
            &self.compare_zero.min_sizes,
            &self.compare_zero.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.compare_zero.clear();
        Ok(())
    }

    fn flush_compare_reg(&mut self) -> Result<(), Error> {
        let count = self.compare_reg.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_compare_reg_batch(
            &self.compare_reg.reg0,
            &self.compare_reg.reg1,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.compare_reg.row_indices,
            &self.compare_reg.handles,
            &self.compare_reg.min_sizes,
            &self.compare_reg.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.compare_reg.clear();
        Ok(())
    }

    fn flush_compare_imm(&mut self) -> Result<(), Error> {
        let count = self.compare_imm.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_compare_imm_batch(
            &self.compare_imm.reg0,
            &self.compare_imm.displacements,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.compare_imm.row_indices,
            &self.compare_imm.handles,
            &self.compare_imm.min_sizes,
            &self.compare_imm.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.compare_imm.clear();
        Ok(())
    }

    fn flush_image_address(&mut self) -> Result<(), Error> {
        let count = self.image_address.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_image_address_batch(
            &self.image_address.reg0,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        Self::finalize_spans(
            &mut self.rows,
            &self.image_address.row_indices,
            &self.image_address.handles,
            &self.image_address.min_sizes,
            &self.image_address.max_sizes,
            &self.scratch_offsets[..count],
            &self.scratch_lengths[..count],
        )?;
        self.image_address.clear();
        Ok(())
    }

    fn flush_returns(&mut self) -> Result<(), Error> {
        let count = self.returns.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        let handle = self.footprints.get_or_intern_zero_reg(&mut self.encoded);
        encode_return_batch(
            count,
            self.encoded.bytes_buffer_mut(),
            &mut self.scratch_offsets[..count],
            &mut self.scratch_lengths[..count],
        );
        if let Some(bad_lane) = validate_declared_sizes_batch(
            &self.scratch_lengths[..count],
            &self.returns.min_sizes,
            &self.returns.max_sizes,
        ) {
            let bad_instruction =
                self.rows[self.returns.row_indices[bad_lane] as usize].instruction;
            return Err(Error::SizeDeclarationMismatch(bad_instruction));
        }
        for lane in 0..count {
            let row = &mut self.rows[self.returns.row_indices[lane] as usize];
            row.code = SelectedFormEncodedByteSpan {
                offset: self.scratch_offsets[lane],
                byte_count: 1,
            };
            row.footprint = handle;
        }
        self.returns.clear();
        Ok(())
    }

    fn flush_copy_bytes_tile(
        tile: &mut CopyBytesTile,
        is_vector: bool,
        rows: &mut [SelectedFormEncodingRow],
        encoded: &mut SelectedFormEncodedRowStore,
        scratch_offsets: &mut [u32],
        scratch_lengths: &mut [u16],
    ) -> Result<(), Error> {
        let count = tile.row_indices.len();
        if count == 0 {
            return Ok(());
        }
        encode_copy_bytes_batch(
            is_vector,
            &tile.source_codes,
            &tile.destination_codes,
            &tile.count_codes,
            &tile.cursor_codes,
            &tile.scratch_codes,
            encoded.bytes_buffer_mut(),
            &mut scratch_offsets[..count],
            &mut scratch_lengths[..count],
        );
        Self::finalize_spans(
            rows,
            &tile.row_indices,
            &tile.handles,
            &tile.min_sizes,
            &tile.max_sizes,
            &scratch_offsets[..count],
            &scratch_lengths[..count],
        )?;
        tile.clear();
        Ok(())
    }

    fn flush_all(&mut self) -> Result<(), Error> {
        self.flush_copy_i64()?;
        Self::flush_frame64_tile(
            &mut self.frame_address,
            0x8d,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_frame64_tile(
            &mut self.load64_frame,
            0x8b,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_frame64_tile(
            &mut self.store64_frame,
            0x89,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_packed128_tile(
            &mut self.packed_load128_frame,
            true,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_packed128_tile(
            &mut self.packed_store128_frame,
            false,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        for form in [
            FrameNarrowForm::Load32,
            FrameNarrowForm::Load16,
            FrameNarrowForm::Load8,
            FrameNarrowForm::Store32,
            FrameNarrowForm::Store16,
            FrameNarrowForm::Store8,
        ] {
            self.flush_frame_narrow(form)?;
        }
        self.flush_materialize_imm()?;
        self.flush_materialize_zero()?;
        Self::flush_mem64_tile(
            &mut self.load64_mem,
            0x8b,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_mem64_tile(
            &mut self.store64_mem,
            0x89,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_mem64_tile(
            &mut self.address_offset_mem,
            0x8d,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        for form in [
            OrdinaryMemNarrowForm::Load32,
            OrdinaryMemNarrowForm::Load16,
            OrdinaryMemNarrowForm::Load8,
            OrdinaryMemNarrowForm::Store32,
            OrdinaryMemNarrowForm::Store16,
            OrdinaryMemNarrowForm::Store8,
        ] {
            self.flush_mem_narrow(form)?;
        }
        self.flush_compare_zero()?;
        self.flush_compare_reg()?;
        self.flush_compare_imm()?;
        self.flush_image_address()?;
        self.flush_returns()?;
        Self::flush_copy_bytes_tile(
            &mut self.copy_bytes,
            false,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Self::flush_copy_bytes_tile(
            &mut self.vector_copy_bytes,
            true,
            &mut self.rows,
            &mut self.encoded,
            &mut self.scratch_offsets,
            &mut self.scratch_lengths,
        )?;
        Ok(())
    }

    #[inline(always)]
    fn push_pending_row(
        &mut self,
        instruction: SelectedInstructionId,
        alternative: MachineAlternativeKey,
        state: SelectedFormEncodingState,
        address: Option<ResolvedPhysicalAddress>,
    ) -> Result<u32, Error> {
        record_row_count(&mut self.counts, &state)?;
        let row_index = self.rows.len() as u32;
        let address_handle = address
            .map(|value| self.encoded.push_address(value))
            .unwrap_or_default();
        self.rows.push(SelectedFormEncodingRow {
            instruction,
            alternative,
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state,
            address: address_handle,
            code: SelectedFormEncodedByteSpan::default(),
            footprint: SelectedFormDecodedFootprintHandle::default(),
        });
        Ok(row_index)
    }

    /// Attempts to bin one canonical x86-64 instruction into its homogeneous
    /// SIMD tile (or O(1) deferred-control table). Returns `Ok(true)` when
    /// handled, `Ok(false)` when the instruction belongs to a cold/non-tiled
    /// form and must be encoded directly by `row_encoding::encode_row`.
    #[inline(always)]
    fn try_bin_x86_64_row(
        &mut self,
        target: NativeTarget,
        selected: &SelectedInstruction,
        machine: &PostAllocationMachineInstruction<'_>,
        physical: &ValidatedPhysicalRegisterModel,
        address: Option<ResolvedPhysicalAddress>,
    ) -> Result<bool, Error> {
        let key = machine.alternative.key;
        let ops = machine.operands;

        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "homogeneous SIMD bucketing over 595+ variant ISA catalog; cold forms route to row_encoding"
        )]
        match selected.kind {
            // --- Deferred control flow (130k ops) ---
            Kind::Jump
            | Kind::ConditionalBranchNonZero
            | Kind::ConditionalBranchZero
            | Kind::ConditionalBranchU64LessThan
            | Kind::ConditionalBranchI64LessThan
            | Kind::ConditionalBranchU64GreaterOrEqual
            | Kind::ConditionalBranchI64GreaterOrEqual
            | Kind::ConditionalBranchU64LessOrEqual
            | Kind::ConditionalBranchU64GreaterThan => {
                if address.is_some() {
                    return Ok(false);
                }
                let alternatives =
                    self.control_forms
                        .get_or_encode(target, selected.kind, machine, physical)?;
                let state = SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    alternatives,
                };
                self.push_pending_row(selected.id, key, state, None)?;
                return Ok(true);
            }

            // --- CopyI64 (226k ops) ---
            Kind::CopyI64 => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::CopyI64,
                            variant: 0,
                        })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return Ok(false);
                }
                let (Some(src), Some(dst)) = (
                    canonical_gpr64_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                ) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::CopyI64,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let handle = self.footprints.get_or_intern_two_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::CopyI64,
                    src,
                    dst,
                    ops[0].view,
                    ops[1].view,
                    TwoRegAccessMode::Read0Write1,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                self.copy_i64
                    .push(row_index, src, dst, handle, min_size, max_size);
                if self.copy_i64.is_full() {
                    self.flush_copy_i64()?;
                }
                return Ok(true);
            }

            // --- FrameAddress (219k ops) & Load64Frame (118k ops) ---
            Kind::FrameAddress { slot, byte_offset } | Kind::Load64Frame { slot, byte_offset } => {
                let is_addr = matches!(selected.kind, Kind::FrameAddress { .. });
                let expected_symbolic = PhysicalAddressOperation::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: if is_addr {
                        FrameSlotAccessKind::Address
                    } else {
                        FrameSlotAccessKind::Load { byte_width: 8 }
                    },
                });
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.frame_alignment_bytes != 1 || resolved.symbolic != expected_symbolic {
                    return Ok(false);
                }
                let Ok(disp) = i32::try_from(resolved.displacement) else {
                    return Ok(false);
                };
                if matches!(slot, FrameStorageSlotId::ActivationBase)
                    && (!is_addr || byte_offset != 0 || disp != 0)
                {
                    return Ok(false);
                }
                let (family, template) = if is_addr {
                    (Family::FrameAddress, BatchEffectsTemplate::FrameAddress)
                } else {
                    (Family::Load64Frame, BatchEffectsTemplate::Load64Frame)
                };
                if key != (MachineAlternativeKey { family, variant: 0 })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return Ok(false);
                }
                let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    template,
                    machine.alternative,
                    Error::ArtifactMismatch,
                )?;
                let handle = self.footprints.get_or_intern_one_reg(
                    &mut self.encoded,
                    template,
                    reg,
                    ops[0].view,
                    false,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    address,
                )?;
                if is_addr {
                    self.frame_address
                        .push(row_index, reg, disp, handle, min_size, max_size);
                    if self.frame_address.is_full() {
                        Self::flush_frame64_tile(
                            &mut self.frame_address,
                            0x8d,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                } else {
                    self.load64_frame
                        .push(row_index, reg, disp, handle, min_size, max_size);
                    if self.load64_frame.is_full() {
                        Self::flush_frame64_tile(
                            &mut self.load64_frame,
                            0x8b,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                }
                return Ok(true);
            }

            // --- Store64 frame (91k ops) ---
            Kind::Store64 { slot, byte_offset } => {
                if matches!(
                    slot,
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. }
                ) {
                    return Ok(false);
                }
                let expected_symbolic = PhysicalAddressOperation::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 8 },
                });
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.frame_alignment_bytes != 1 || resolved.symbolic != expected_symbolic {
                    return Ok(false);
                }
                let Ok(disp) = i32::try_from(resolved.displacement) else {
                    return Ok(false);
                };
                if key
                    != (MachineAlternativeKey {
                        family: Family::Store64,
                        variant: 0,
                    })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[0].view == ops[1].view
                {
                    return Ok(false);
                }
                let (Some(val_code), Some(scratch_code)) = (
                    canonical_gpr64_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                ) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::Store64,
                    machine.alternative,
                    Error::ArtifactMismatch,
                )?;
                let handle = self.footprints.get_or_intern_two_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::Store64,
                    val_code,
                    scratch_code,
                    ops[0].view,
                    ops[1].view,
                    TwoRegAccessMode::Read0Write1,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    address,
                )?;
                self.store64_frame
                    .push(row_index, val_code, disp, handle, min_size, max_size);
                if self.store64_frame.is_full() {
                    Self::flush_frame64_tile(
                        &mut self.store64_frame,
                        0x89,
                        &mut self.rows,
                        &mut self.encoded,
                        &mut self.scratch_offsets,
                        &mut self.scratch_lengths,
                    )?;
                }
                return Ok(true);
            }

            // --- PackedLoad128Frame & PackedStore128Frame (75k ops) ---
            Kind::PackedLoad128Frame { slot, byte_offset }
            | Kind::PackedStore128Frame { slot, byte_offset } => {
                let is_load = matches!(selected.kind, Kind::PackedLoad128Frame { .. });
                if matches!(slot, FrameStorageSlotId::ActivationBase)
                    || (!is_load && matches!(slot, FrameStorageSlotId::Incoming { .. }))
                {
                    return Ok(false);
                }
                let expected_symbolic = PhysicalAddressOperation::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: if is_load {
                        FrameSlotAccessKind::Load { byte_width: 16 }
                    } else {
                        FrameSlotAccessKind::Store { byte_width: 16 }
                    },
                });
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.frame_alignment_bytes != 1 || resolved.symbolic != expected_symbolic {
                    return Ok(false);
                }
                let Ok(disp) = i32::try_from(resolved.displacement) else {
                    return Ok(false);
                };
                let (family, template, mode) = if is_load {
                    (
                        Family::PackedLoad128Frame,
                        BatchEffectsTemplate::PackedLoad128Frame,
                        TwoRegAccessMode::Write0Write1,
                    )
                } else {
                    (
                        Family::PackedStore128Frame,
                        BatchEffectsTemplate::PackedStore128Frame,
                        TwoRegAccessMode::Read0Write1,
                    )
                };
                if key != (MachineAlternativeKey { family, variant: 0 })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return Ok(false);
                }
                let (Some(xmm_code), Some(scratch_code)) = (
                    canonical_xmm128_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                ) else {
                    return Ok(false);
                };
                if xmm_code >= 16 {
                    return Ok(false);
                }
                self.validated_templates.verify(
                    template,
                    machine.alternative,
                    Error::ArtifactMismatch,
                )?;
                let handle = self.footprints.get_or_intern_two_reg(
                    &mut self.encoded,
                    template,
                    xmm_code,
                    scratch_code,
                    ops[0].view,
                    ops[1].view,
                    mode,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    address,
                )?;
                if is_load {
                    self.packed_load128_frame
                        .push(row_index, xmm_code, disp, handle, min_size, max_size);
                    if self.packed_load128_frame.is_full() {
                        Self::flush_packed128_tile(
                            &mut self.packed_load128_frame,
                            true,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                } else {
                    self.packed_store128_frame
                        .push(row_index, xmm_code, disp, handle, min_size, max_size);
                    if self.packed_store128_frame.is_full() {
                        Self::flush_packed128_tile(
                            &mut self.packed_store128_frame,
                            false,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                }
                return Ok(true);
            }

            // --- Narrow Frame Loads & Stores (14k ops) ---
            Kind::Load32Frame { slot, byte_offset }
            | Kind::Load16Frame { slot, byte_offset }
            | Kind::Load8Frame { slot, byte_offset }
            | Kind::Store32Frame { slot, byte_offset }
            | Kind::Store16Frame { slot, byte_offset }
            | Kind::Store8Frame { slot, byte_offset } => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "narrow frame subset matched by outer arm"
                )]
                let (form, width, is_load, family, template) = match selected.kind {
                    Kind::Load32Frame { .. } => (
                        FrameNarrowForm::Load32,
                        4u8,
                        true,
                        Family::Load32Frame,
                        BatchEffectsTemplate::Load32Frame,
                    ),
                    Kind::Load16Frame { .. } => (
                        FrameNarrowForm::Load16,
                        2u8,
                        true,
                        Family::Load16Frame,
                        BatchEffectsTemplate::Load16Frame,
                    ),
                    Kind::Load8Frame { .. } => (
                        FrameNarrowForm::Load8,
                        1u8,
                        true,
                        Family::Load8Frame,
                        BatchEffectsTemplate::Load8Frame,
                    ),
                    Kind::Store32Frame { .. } => (
                        FrameNarrowForm::Store32,
                        4u8,
                        false,
                        Family::Store32Frame,
                        BatchEffectsTemplate::Store32Frame,
                    ),
                    Kind::Store16Frame { .. } => (
                        FrameNarrowForm::Store16,
                        2u8,
                        false,
                        Family::Store16Frame,
                        BatchEffectsTemplate::Store16Frame,
                    ),
                    Kind::Store8Frame { .. } => (
                        FrameNarrowForm::Store8,
                        1u8,
                        false,
                        Family::Store8Frame,
                        BatchEffectsTemplate::Store8Frame,
                    ),
                    _ => unreachable!(),
                };
                if matches!(slot, FrameStorageSlotId::ActivationBase)
                    || (!is_load && matches!(slot, FrameStorageSlotId::Incoming { .. }))
                {
                    return Ok(false);
                }
                let expected_symbolic = PhysicalAddressOperation::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: if is_load {
                        FrameSlotAccessKind::Load { byte_width: width }
                    } else {
                        FrameSlotAccessKind::Store { byte_width: width }
                    },
                });
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.frame_alignment_bytes != 1 || resolved.symbolic != expected_symbolic {
                    return Ok(false);
                }
                let Ok(disp) = i32::try_from(resolved.displacement) else {
                    return Ok(false);
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return Ok(false);
                }
                let (reg_code, handle) = if is_load {
                    if ops.len() != 1 || ops[0].operand != 0 {
                        return Ok(false);
                    }
                    let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                        return Ok(false);
                    };
                    self.validated_templates.verify(
                        template,
                        machine.alternative,
                        Error::ArtifactMismatch,
                    )?;
                    let handle = self.footprints.get_or_intern_one_reg(
                        &mut self.encoded,
                        template,
                        reg,
                        ops[0].view,
                        false,
                    );
                    (reg, handle)
                } else {
                    if ops.len() != 2
                        || ops[0].operand != 0
                        || ops[1].operand != 1
                        || ops[0].view == ops[1].view
                    {
                        return Ok(false);
                    }
                    let (Some(val_code), Some(scratch_code)) = (
                        canonical_gpr64_code(ops[0].view),
                        canonical_gpr64_code(ops[1].view),
                    ) else {
                        return Ok(false);
                    };
                    self.validated_templates.verify(
                        template,
                        machine.alternative,
                        Error::ArtifactMismatch,
                    )?;
                    let handle = self.footprints.get_or_intern_two_reg(
                        &mut self.encoded,
                        template,
                        val_code,
                        scratch_code,
                        ops[0].view,
                        ops[1].view,
                        TwoRegAccessMode::Read0Write1,
                    );
                    (val_code, handle)
                };
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    address,
                )?;
                let tile = &mut self.frame_narrow[form as usize];
                tile.push(row_index, reg_code, disp, handle, min_size, max_size);
                if tile.is_full() {
                    self.flush_frame_narrow(form)?;
                }
                return Ok(true);
            }

            // --- MaterializeI64 (94k ops) ---
            Kind::MaterializeI64 { value } => {
                if address.is_some()
                    || key.family != Family::MaterializeI64
                    || key.variant > 1
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return Ok(false);
                }
                let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                    return Ok(false);
                };
                let bits = match value {
                    IntegerValue::Signed(signed_value) => {
                        let Ok(converted) = i64::try_from(signed_value) else {
                            return Ok(false);
                        };
                        converted as u64
                    }
                    IntegerValue::Unsigned(unsigned_value) => {
                        let Ok(converted) = u64::try_from(unsigned_value) else {
                            return Ok(false);
                        };
                        converted
                    }
                };
                if key.variant == 1 {
                    if bits != 0 {
                        return Ok(false);
                    }
                    self.validated_templates.verify(
                        BatchEffectsTemplate::MaterializeI64Zero,
                        machine.alternative,
                        Error::ImplicitFootprintMismatch(selected.id),
                    )?;
                    let handle = self.footprints.get_or_intern_one_reg(
                        &mut self.encoded,
                        BatchEffectsTemplate::MaterializeI64Zero,
                        reg,
                        ops[0].view,
                        false,
                    );
                    let (min_size, max_size) = size_bounds(machine.alternative.size);
                    let row_index = self.push_pending_row(
                        selected.id,
                        key,
                        SelectedFormEncodingState::Encoded,
                        None,
                    )?;
                    self.materialize_zero
                        .push(row_index, reg, handle, min_size, max_size);
                    if self.materialize_zero.is_full() {
                        self.flush_materialize_zero()?;
                    }
                } else {
                    self.validated_templates.verify(
                        BatchEffectsTemplate::MaterializeI64Imm,
                        machine.alternative,
                        Error::ImplicitFootprintMismatch(selected.id),
                    )?;
                    let handle = self.footprints.get_or_intern_one_reg(
                        &mut self.encoded,
                        BatchEffectsTemplate::MaterializeI64Imm,
                        reg,
                        ops[0].view,
                        false,
                    );
                    let (min_size, max_size) = size_bounds(machine.alternative.size);
                    let row_index = self.push_pending_row(
                        selected.id,
                        key,
                        SelectedFormEncodingState::Encoded,
                        None,
                    )?;
                    self.materialize_imm
                        .push(row_index, reg, bits, handle, min_size, max_size);
                    if self.materialize_imm.is_full() {
                        self.flush_materialize_imm()?;
                    }
                }
                return Ok(true);
            }

            // --- Ordinary Pointer Memory (44k ops) ---
            Kind::Load64 { byte_offset }
            | Kind::Load32 { byte_offset }
            | Kind::Load16 { byte_offset }
            | Kind::Load8 { byte_offset }
            | Kind::Store {
                byte_size: 1 | 2 | 4 | 8,
                byte_offset,
            }
            | Kind::AddressOffset { byte_offset } => {
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.displacement != i64::from(byte_offset) {
                    return Ok(false);
                }
                let Ok(disp) = i32::try_from(resolved.displacement) else {
                    return Ok(false);
                };
                if ops.len() != 2 || ops[0].operand != 0 || ops[1].operand != 1 {
                    return Ok(false);
                }
                let (Some(base_code), Some(reg_code)) = (
                    canonical_gpr64_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                ) else {
                    return Ok(false);
                };
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "ordinary pointer memory subset matched by outer arm"
                )]
                let (expected_symbolic, family, template, access_mode) = match selected.kind {
                    Kind::Load64 { .. } => (
                        PhysicalAddressOperation::Load {
                            byte_size: 8,
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::Load64,
                        BatchEffectsTemplate::Load64,
                        TwoRegAccessMode::Read0Write1,
                    ),
                    Kind::Load32 { .. } => (
                        PhysicalAddressOperation::Load {
                            byte_size: 4,
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::Load32,
                        BatchEffectsTemplate::Load32,
                        TwoRegAccessMode::Read0Write1,
                    ),
                    Kind::Load16 { .. } => (
                        PhysicalAddressOperation::Load {
                            byte_size: 2,
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::Load16,
                        BatchEffectsTemplate::Load16,
                        TwoRegAccessMode::Read0Write1,
                    ),
                    Kind::Load8 { .. } => (
                        PhysicalAddressOperation::Load {
                            byte_size: 1,
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::Load8,
                        BatchEffectsTemplate::Load8,
                        TwoRegAccessMode::Read0Write1,
                    ),
                    Kind::Store { byte_size, .. } => (
                        PhysicalAddressOperation::Store {
                            byte_size,
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::Store,
                        BatchEffectsTemplate::Store,
                        TwoRegAccessMode::Read0Read1,
                    ),
                    Kind::AddressOffset { .. } => (
                        PhysicalAddressOperation::AddressOffset {
                            base_operand: 0,
                            byte_offset,
                        },
                        Family::AddressOffset,
                        BatchEffectsTemplate::AddressOffset,
                        TwoRegAccessMode::Read0Write1,
                    ),
                    _ => unreachable!(),
                };
                if resolved.symbolic != expected_symbolic
                    || key != (MachineAlternativeKey { family, variant: 0 })
                {
                    return Ok(false);
                }
                self.validated_templates.verify(
                    template,
                    machine.alternative,
                    Error::ArtifactMismatch,
                )?;
                let handle = self.footprints.get_or_intern_two_reg(
                    &mut self.encoded,
                    template,
                    base_code,
                    reg_code,
                    ops[0].view,
                    ops[1].view,
                    access_mode,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    address,
                )?;
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "ordinary pointer memory subset matched by outer arm"
                )]
                match selected.kind {
                    Kind::Load64 { .. } => {
                        self.load64_mem.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if self.load64_mem.is_full() {
                            Self::flush_mem64_tile(
                                &mut self.load64_mem,
                                0x8b,
                                &mut self.rows,
                                &mut self.encoded,
                                &mut self.scratch_offsets,
                                &mut self.scratch_lengths,
                            )?;
                        }
                    }
                    Kind::Store { byte_size: 8, .. } => {
                        self.store64_mem.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if self.store64_mem.is_full() {
                            Self::flush_mem64_tile(
                                &mut self.store64_mem,
                                0x89,
                                &mut self.rows,
                                &mut self.encoded,
                                &mut self.scratch_offsets,
                                &mut self.scratch_lengths,
                            )?;
                        }
                    }
                    Kind::AddressOffset { .. } => {
                        self.address_offset_mem.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if self.address_offset_mem.is_full() {
                            Self::flush_mem64_tile(
                                &mut self.address_offset_mem,
                                0x8d,
                                &mut self.rows,
                                &mut self.encoded,
                                &mut self.scratch_offsets,
                                &mut self.scratch_lengths,
                            )?;
                        }
                    }
                    Kind::Load32 { .. } => {
                        let form = OrdinaryMemNarrowForm::Load32;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    Kind::Load16 { .. } => {
                        let form = OrdinaryMemNarrowForm::Load16;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    Kind::Load8 { .. } => {
                        let form = OrdinaryMemNarrowForm::Load8;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    Kind::Store { byte_size: 4, .. } => {
                        let form = OrdinaryMemNarrowForm::Store32;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    Kind::Store { byte_size: 2, .. } => {
                        let form = OrdinaryMemNarrowForm::Store16;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    Kind::Store { byte_size: 1, .. } => {
                        let form = OrdinaryMemNarrowForm::Store8;
                        let tile = &mut self.mem_narrow[form as usize];
                        tile.push(
                            row_index, base_code, reg_code, disp, handle, min_size, max_size,
                        );
                        if tile.is_full() {
                            self.flush_mem_narrow(form)?;
                        }
                    }
                    _ => unreachable!(),
                }
                return Ok(true);
            }

            // --- CompareI64Zero, CompareI64, CompareI64Immediate (48k ops) ---
            Kind::CompareI64Zero => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::CompareI64Zero,
                            variant: 0,
                        })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return Ok(false);
                }
                let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::CompareI64Zero,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let handle = self.footprints.get_or_intern_one_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::CompareI64Zero,
                    reg,
                    ops[0].view,
                    true,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                self.compare_zero
                    .push(row_index, reg, handle, min_size, max_size);
                if self.compare_zero.is_full() {
                    self.flush_compare_zero()?;
                }
                return Ok(true);
            }

            Kind::CompareI64 => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::CompareI64,
                            variant: 0,
                        })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return Ok(false);
                }
                let (Some(left), Some(right)) = (
                    canonical_gpr64_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                ) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::CompareI64,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let handle = self.footprints.get_or_intern_two_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::CompareI64,
                    left,
                    right,
                    ops[0].view,
                    ops[1].view,
                    TwoRegAccessMode::Read0Read1,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                self.compare_reg
                    .push(row_index, left, right, handle, min_size, max_size);
                if self.compare_reg.is_full() {
                    self.flush_compare_reg()?;
                }
                return Ok(true);
            }

            Kind::CompareI64Immediate { immediate } => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::CompareI64Immediate,
                            variant: 0,
                        })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return Ok(false);
                }
                let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                    return Ok(false);
                };
                let imm = match immediate {
                    IntegerValue::Unsigned(raw) if raw <= i32::MAX as u128 => raw as i32,
                    IntegerValue::Signed(raw) => {
                        let Ok(value) = i32::try_from(raw) else {
                            return Ok(false);
                        };
                        value
                    }
                    IntegerValue::Unsigned(_) => return Ok(false),
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::CompareI64Immediate,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let handle = self.footprints.get_or_intern_one_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::CompareI64Immediate,
                    reg,
                    ops[0].view,
                    true,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                self.compare_imm
                    .push(row_index, reg, imm, handle, min_size, max_size);
                if self.compare_imm.is_full() {
                    self.flush_compare_imm()?;
                }
                return Ok(true);
            }

            // --- ImageAddress (12k ops) ---
            Kind::ImageAddress { reference } => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::ImageAddress,
                            variant: 0,
                        })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return Ok(false);
                }
                let Some(reg) = canonical_gpr64_code(ops[0].view) else {
                    return Ok(false);
                };
                self.validated_templates.verify(
                    BatchEffectsTemplate::ImageAddress,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let handle = self.footprints.get_or_intern_one_reg(
                    &mut self.encoded,
                    BatchEffectsTemplate::ImageAddress,
                    reg,
                    ops[0].view,
                    false,
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let state = SelectedFormEncodingState::UnresolvedImageAddress {
                    fixup: Arc::new(SelectedFormImageAddressFixup {
                        reference,
                        fields: ImageAddressFields::X86_64Relative32 {
                            patch_offset: u64::from(
                                isa_x86_64::X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET,
                            ),
                        },
                    }),
                };
                let row_index = self.push_pending_row(selected.id, key, state, None)?;
                self.image_address
                    .push(row_index, reg, handle, min_size, max_size);
                if self.image_address.is_full() {
                    self.flush_image_address()?;
                }
                return Ok(true);
            }

            // --- Returns (17k ops) ---
            Kind::ReturnUnit | Kind::ReturnScalar | Kind::ReturnAggregate { .. } => {
                if address.is_some() {
                    return Ok(false);
                }
                let valid = match selected.kind {
                    Kind::ReturnUnit => {
                        key == (MachineAlternativeKey {
                            family: Family::ReturnUnit,
                            variant: 0,
                        }) && ops.is_empty()
                    }
                    Kind::ReturnScalar => {
                        key == (MachineAlternativeKey {
                            family: Family::ReturnScalar,
                            variant: 0,
                        }) && ops.len() == 1
                            && (canonical_gpr64_code(ops[0].view) == Some(0)
                                || ops[0].view == canonical_xmm0_view_id())
                    }
                    Kind::ReturnAggregate { fragment_count } => {
                        key == (MachineAlternativeKey {
                            family: Family::ReturnAggregate,
                            variant: 0,
                        }) && match fragment_count {
                            1 => {
                                ops.len() == 1
                                    && (canonical_gpr64_code(ops[0].view) == Some(0)
                                        || ops[0].view == canonical_xmm0_view_id())
                            }
                            2 => {
                                ops.len() == 2
                                    && canonical_gpr64_code(ops[0].view) == Some(0)
                                    && canonical_gpr64_code(ops[1].view) == Some(2)
                            }
                            _ => false,
                        }
                    }
                    _ => unreachable!(),
                };
                if !valid {
                    return Ok(false);
                }
                self.validated_templates.verify(
                    BatchEffectsTemplate::Return,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                self.returns.push(row_index, min_size, max_size);
                if self.returns.is_full() {
                    self.flush_returns()?;
                }
                return Ok(true);
            }

            // --- CopyBytes & VectorCopyBytes (63k ops) ---
            Kind::CopyBytes | Kind::VectorCopyBytes => {
                let is_vector = matches!(selected.kind, Kind::VectorCopyBytes);
                let (family, template) = if is_vector {
                    (
                        Family::VectorCopyBytes,
                        BatchEffectsTemplate::VectorCopyBytes,
                    )
                } else {
                    (Family::CopyBytes, BatchEffectsTemplate::CopyBytes)
                };
                if address.is_some()
                    || key != (MachineAlternativeKey { family, variant: 0 })
                    || ops.len() != 5
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[2].operand != 2
                    || ops[3].operand != 3
                    || ops[4].operand != 4
                {
                    return Ok(false);
                }
                let (Some(r0), Some(r1), Some(r2), Some(r3), Some(r4)) = (
                    canonical_gpr64_code(ops[0].view),
                    canonical_gpr64_code(ops[1].view),
                    canonical_gpr64_code(ops[2].view),
                    canonical_gpr64_code(ops[3].view),
                    canonical_gpr64_code(ops[4].view),
                ) else {
                    return Ok(false);
                };
                // Enforce `byte_loop_registers::<5>(..., preserved = 3)`: cursor and scratch
                // must be disjoint from all earlier registers.
                if r3 == r0 || r3 == r1 || r3 == r2 || r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3
                {
                    return Ok(false);
                }
                self.validated_templates.verify(
                    template,
                    machine.alternative,
                    Error::ImplicitFootprintMismatch(selected.id),
                )?;
                let reads = [ops[0].view, ops[1].view, ops[2].view];
                let writes = [ops[3].view, ops[4].view];
                let handle = self.encoded.intern_footprint_parts(
                    &reads,
                    &writes,
                    canonical_batch_effects(template),
                );
                let (min_size, max_size) = size_bounds(machine.alternative.size);
                let row_index = self.push_pending_row(
                    selected.id,
                    key,
                    SelectedFormEncodingState::Encoded,
                    None,
                )?;
                if is_vector {
                    self.vector_copy_bytes.push(
                        row_index,
                        [r0, r1, r2, r3, r4],
                        handle,
                        min_size,
                        max_size,
                    );
                    if self.vector_copy_bytes.is_full() {
                        Self::flush_copy_bytes_tile(
                            &mut self.vector_copy_bytes,
                            true,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                } else {
                    self.copy_bytes.push(
                        row_index,
                        [r0, r1, r2, r3, r4],
                        handle,
                        min_size,
                        max_size,
                    );
                    if self.copy_bytes.is_full() {
                        Self::flush_copy_bytes_tile(
                            &mut self.copy_bytes,
                            false,
                            &mut self.rows,
                            &mut self.encoded,
                            &mut self.scratch_offsets,
                            &mut self.scratch_lengths,
                        )?;
                    }
                }
                return Ok(true);
            }

            _ => {}
        }
        Ok(false)
    }

    fn encode_function(
        &mut self,
        target: NativeTarget,
        use_x86_64_simd_batch: bool,
        function: &SelectedFunction,
        machine_function: &PostAllocationMachineFunction,
        geometry: Option<&machine_code::FunctionTargetFrameLayout>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<(), Error> {
        if function.machine != machine_function.machine
            || function.blocks.len() != machine_function.blocks.len()
        {
            return Err(Error::FunctionRosterMismatch);
        }
        self.slot_table.prepare(machine_function, geometry);
        for (block, machine_block) in function.blocks.iter().zip(&machine_function.blocks) {
            if block.id != machine_block.block
                || block.instructions.len() + 1 != machine_block.instructions.len()
            {
                return Err(Error::BlockRosterMismatch);
            }
            for (operation, machine_instruction) in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
                .zip(&machine_block.instructions)
            {
                if operation.id != machine_instruction.instruction {
                    return Err(Error::InstructionRosterMismatch);
                }
                let address = frame_address::resolve_and_validate(
                    machine_function,
                    geometry,
                    &machine_instruction,
                    &self.slot_table,
                )?;
                if use_x86_64_simd_batch
                    && self.try_bin_x86_64_row(
                        target,
                        operation,
                        &machine_instruction,
                        physical,
                        address,
                    )?
                {
                    continue;
                }
                let row = row_encoding::encode_row(
                    &RowEncodingInputs {
                        target,
                        selected: operation,
                        machine: &machine_instruction,
                        physical,
                        foreign_calls: &function.normalized_foreign_calls,
                        address,
                    },
                    &mut RowEncodingScratch {
                        encoded: &mut self.encoded,
                        control_forms: &mut self.control_forms,
                        x86_64_scratch: &mut self.x86_64_scratch,
                    },
                )?;
                record_row_count(&mut self.counts, &row.state)?;
                self.rows.push(row);
            }
        }
        Ok(())
    }

    /// Encode one single function using recycled SIMD tiles and a warm footprint
    /// table, leaving this function's rows in `self.rows` and bytes/addresses in
    /// `self.encoded` (resetting per-function byte/address arenas first so peak
    /// memory stays O(1 function) per worker while footprints stay warm).
    pub(crate) fn encode_single_function(
        &mut self,
        target: NativeTarget,
        use_x86_64_simd_batch: bool,
        function: &SelectedFunction,
        machine_function: &PostAllocationMachineFunction,
        geometry: Option<&machine_code::FunctionTargetFrameLayout>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<SelectedFormEncodingCounts, Error> {
        self.rows.clear();
        self.counts = SelectedFormEncodingCounts::default();
        self.encoded
            .replace_bytes_and_addresses(Vec::new(), Vec::new());
        self.encode_function(
            target,
            use_x86_64_simd_batch,
            function,
            machine_function,
            geometry,
            physical,
        )?;
        self.flush_all()?;
        Ok(self.counts)
    }

    pub(crate) fn rows(&self) -> &[SelectedFormEncodingRow] {
        &self.rows
    }

    pub(crate) fn encoded(&self) -> &SelectedFormEncodedRowStore {
        &self.encoded
    }

    /// Snapshot the current function's rows and compact store for audit builds
    /// (`retain_stage_inputs == true`).
    pub(crate) fn snapshot_function_encoding(
        &self,
    ) -> (Vec<SelectedFormEncodingRow>, SelectedFormEncodedRowStore) {
        let mut store = SelectedFormEncodedRowStore::with_row_capacity(self.rows.len());
        let mut rows = self.rows.clone();
        let bytes = self.encoded.bytes_slice().to_vec();
        let addresses = self.encoded.addresses_slice().to_vec();
        let handle_map = store.merge_footprints_only(&self.encoded);
        store.replace_bytes_and_addresses(bytes, addresses);
        SelectedFormEncodedRowStore::remap_rows(&mut rows, 0, 0, &handle_map);
        (rows, store)
    }
}

struct WorkerChunk {
    rows: Vec<SelectedFormEncodingRow>,
    store: SelectedFormEncodedRowStore,
    counts: SelectedFormEncodingCounts,
}

/// Encodes every function in `machine` across parallel worker batches using
/// L1d-tiled homogeneous kind buckets + 16-wide SIMD encoding on x86-64, then
/// merges worker row spans, bytes, and addresses in parallel.
pub(super) fn encode_functions(
    functions: &SelectedFunctions,
    machine: &Arc<PostAllocationMachinePlan>,
    physical: &ValidatedPhysicalRegisterModel,
    shared_frame: &Arc<TargetFrameLayoutPlan>,
) -> Result<SelectedFormEncoding, Error> {
    let target = machine.target;
    let row_count = machine.rows.instruction_count();
    if functions.len() != machine.functions().len() {
        return Err(Error::FunctionRosterMismatch);
    }
    let use_x86_64_simd_batch = target.architecture == Architecture::X86_64
        && physical.identity() == isa_x86_64::validated_x86_64_physical_register_model().identity();

    let machines = machine.functions();
    let ranges = optimization_core::function_ranges::instruction_ranges(
        machines
            .iter()
            .map(|function| function.instructions().len()),
        worker_budget::current_workers(),
    );
    let mut parts: Vec<WorkerChunk> = ranges
        .into_par_iter()
        .map(|(range, capacity)| {
            let mut state = WorkerBatchState::new(capacity);
            for index in range {
                let machine_function = machines.get(index).ok_or(Error::FunctionRosterMismatch)?;
                state.encode_function(
                    target,
                    use_x86_64_simd_batch,
                    &functions[index],
                    &machine_function,
                    shared_frame.functions.get(index),
                    physical,
                )?;
            }
            state.flush_all()?;
            Ok::<_, Error>(WorkerChunk {
                rows: state.rows,
                store: state.encoded,
                counts: state.counts,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    if parts.is_empty() {
        let mut encoded = SelectedFormEncodedRowStore::new();
        encoded.seal();
        return Ok(SelectedFormEncoding {
            machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
            rows: Vec::new(),
            encoded: Arc::new(encoded),
            frame: Some(Arc::clone(shared_frame)),
            counts: SelectedFormEncodingCounts::default(),
        });
    }

    if parts.len() == 1 {
        let mut only = parts.pop().expect("non-empty parts");
        only.store.seal();
        return Ok(SelectedFormEncoding {
            machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
            rows: only.rows,
            encoded: Arc::new(only.store),
            frame: Some(Arc::clone(shared_frame)),
            counts: only.counts,
        });
    }

    // Reduce worker counts and compute prefix byte/address bases in O(workers).
    let mut counts = SelectedFormEncodingCounts::default();
    let mut byte_bases = Vec::with_capacity(parts.len());
    let mut addr_bases = Vec::with_capacity(parts.len());
    let mut total_bytes = 0usize;
    let mut total_addrs = 0usize;
    for chunk in &parts {
        counts = add_counts(counts, chunk.counts)?;
        byte_bases.push(u32::try_from(total_bytes).expect("encoded byte store exceeds u32"));
        addr_bases.push(u32::try_from(total_addrs).expect("encoded address store exceeds u32"));
        total_bytes += chunk.store.byte_len();
        total_addrs += chunk.store.address_len();
    }

    // Merge only the deduplicated footprint tables sequentially (~1k entries per worker).
    let part_count = parts.len();
    let (first_slice, rest_slices) = parts.split_at_mut(1);
    let mut merged_store = std::mem::take(&mut first_slice[0].store);
    let mut handle_maps: Vec<Vec<SelectedFormDecodedFootprintHandle>> =
        Vec::with_capacity(rest_slices.len());
    for chunk in rest_slices.iter() {
        handle_maps.push(merged_store.merge_footprints_only(&chunk.store));
    }

    // Remap worker row offsets and footprint handles in parallel across workers 1..N.
    rest_slices
        .par_iter_mut()
        .enumerate()
        .for_each(|(offset_index, chunk)| {
            let part_index = offset_index + 1;
            SelectedFormEncodedRowStore::remap_rows(
                &mut chunk.rows,
                byte_bases[part_index],
                addr_bases[part_index],
                &handle_maps[offset_index],
            );
        });

    // Assemble contiguous byte and address buffers in parallel across all workers.
    let first_bytes_len = merged_store.byte_len();
    let first_addrs_len = merged_store.address_len();
    let mut merged_bytes = vec![0u8; total_bytes];
    let mut byte_targets: Vec<&mut [u8]> = Vec::with_capacity(part_count);
    {
        let mut remaining_bytes = merged_bytes.as_mut_slice();
        let (first_dst, rest) = remaining_bytes.split_at_mut(first_bytes_len);
        byte_targets.push(first_dst);
        remaining_bytes = rest;
        for chunk in rest_slices.iter() {
            let (dst, rest) = remaining_bytes.split_at_mut(chunk.store.byte_len());
            byte_targets.push(dst);
            remaining_bytes = rest;
        }
    }
    let first_bytes_src = merged_store.bytes_slice();
    byte_targets
        .into_par_iter()
        .enumerate()
        .for_each(|(part_index, dst)| {
            let src = if part_index == 0 {
                first_bytes_src
            } else {
                rest_slices[part_index - 1].store.bytes_slice()
            };
            dst.copy_from_slice(src);
        });

    let mut merged_addresses = Vec::new();
    if total_addrs > 0 {
        let placeholder_addr = if first_addrs_len > 0 {
            merged_store.addresses_slice()[0]
        } else {
            rest_slices
                .iter()
                .find_map(|chunk| chunk.store.addresses_slice().first().copied())
                .expect("total_addrs > 0 guarantees at least one address")
        };
        merged_addresses.resize(total_addrs, placeholder_addr);
        let mut addr_targets: Vec<&mut [ResolvedPhysicalAddress]> = Vec::with_capacity(part_count);
        {
            let mut remaining_addrs = merged_addresses.as_mut_slice();
            let (first_dst, rest) = remaining_addrs.split_at_mut(first_addrs_len);
            addr_targets.push(first_dst);
            remaining_addrs = rest;
            for chunk in rest_slices.iter() {
                let (dst, rest) = remaining_addrs.split_at_mut(chunk.store.address_len());
                addr_targets.push(dst);
                remaining_addrs = rest;
            }
        }
        let first_addrs_src = merged_store.addresses_slice();
        addr_targets
            .into_par_iter()
            .enumerate()
            .for_each(|(part_index, dst)| {
                let src = if part_index == 0 {
                    first_addrs_src
                } else {
                    rest_slices[part_index - 1].store.addresses_slice()
                };
                dst.copy_from_slice(src);
            });
    }

    merged_store.replace_bytes_and_addresses(merged_bytes, merged_addresses);
    merged_store.seal();

    let mut iter = parts.into_iter();
    let mut rows = iter.next().expect("non-empty parts").rows;
    rows.reserve_exact(row_count.saturating_sub(rows.len()));
    for mut chunk in iter {
        rows.append(&mut chunk.rows);
    }

    Ok(SelectedFormEncoding {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        rows,
        encoded: Arc::new(merged_store),
        frame: Some(Arc::clone(shared_frame)),
        counts,
    })
}
