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
    aarch64: Aarch64FastState,
}

// --- AArch64 zero-alloc fast row encoder & per-worker direct-mapped footprint cache ---

const AARCH64_FP_CACHE_SIZE: usize = 4096;
const AARCH64_FP_CACHE_MASK: usize = AARCH64_FP_CACHE_SIZE - 1;
const AARCH64_VAL_CACHE_SIZE: usize = 128;
const AARCH64_VAL_CACHE_MASK: usize = AARCH64_VAL_CACHE_SIZE - 1;

#[derive(Clone, Copy)]
#[repr(u8)]
enum Aarch64FastTemplate {
    Read0Write1 = 0,  // CopyI64, shifts, extends, AddSubImm, AddressOffset, Bitwise*Imm
    Write0 = 1,       // MaterializeI64
    Read01Write2 = 2, // 3-reg ALU (Add, Sub, Mul, And, Or, Xor, ByteViewAddress, ShiftedAlu)
    Compare0 = 3,     // CompareI64Zero, CompareI64Immediate (defs nzcv)
    Compare01 = 4,    // CompareI64, CompareShifted, TestShifted (defs nzcv)
    Return = 5,       // ReturnUnit / ReturnScalar (uses x30, defs pc)
    MemLoad8 = 6,
    MemLoad16 = 7,
    MemLoad32 = 8,
    MemLoad64 = 9,
    MemStore = 10,
    FrameLoad8 = 11,
    FrameLoad16 = 12,
    FrameLoad32 = 13,
    FrameLoad64 = 14,
    FrameStore = 15, // Store64 (frame), Store8/16/32Frame (reads [0], writes [1], uses sp)
    FrameAddress = 16, // FrameAddress (writes [0], uses sp, trap=NeverV1)
    Cset = 17,       // MaterializeBoolean* (writes [0], uses nzcv)
    Csel = 18,       // SelectI64 / SelectTransformedI64 (reads [0,1], writes [2], uses nzcv)
    MemLoadPair = 19, // Load64Pair (reads [0], writes [1, 2], 16 B)
    MemStorePair = 20, // Store64Pair (reads [0, 1, 2], writes [])
}

#[derive(Clone, Copy, Default)]
struct Aarch64FpSlot {
    key: u64,
    handle: SelectedFormDecodedFootprintHandle,
}

struct Aarch64FastState {
    initialized: bool,
    gpr64_by_view: [u8; 256],
    x0_view: RegisterViewId,
    sp_view: RegisterViewId,
    x30_view: RegisterViewId,
    sp_units: Vec<register_model::RegisterUnitId>,
    nzcv_units: Vec<register_model::RegisterUnitId>,
    pc_units: Vec<register_model::RegisterUnitId>,
    x30_units: Vec<register_model::RegisterUnitId>,
    // 128-entry direct-mapped cache of `(Arc<MachineAlternative> ptr, v_slot)` so
    // distinct instruction families sharing a template never thrash each other.
    validated: [(usize, u8); AARCH64_VAL_CACHE_SIZE],
    fp_cache: Vec<Aarch64FpSlot>,
}

impl Aarch64FastState {
    fn new() -> Self {
        Self {
            initialized: false,
            gpr64_by_view: [255; 256],
            x0_view: RegisterViewId(u16::MAX),
            sp_view: RegisterViewId(u16::MAX),
            x30_view: RegisterViewId(u16::MAX),
            sp_units: Vec::new(),
            nzcv_units: Vec::new(),
            pc_units: Vec::new(),
            x30_units: Vec::new(),
            validated: [(0, 0); AARCH64_VAL_CACHE_SIZE],
            fp_cache: Vec::new(),
        }
    }

    fn ensure_init(&mut self, physical: &ValidatedPhysicalRegisterModel) {
        if self.initialized {
            return;
        }
        self.initialized = true;
        for view in &physical.model().views {
            let slot = usize::from(view.id.0);
            if slot < self.gpr64_by_view.len()
                && view.allocatable
                && let Some(code) =
                    target_aarch64::Aarch64RegisterBank::X.encoding(physical, view.id)
            {
                self.gpr64_by_view[slot] = code;
            }
        }
        if let Some(v) = physical.model().view_named("x0") {
            self.x0_view = v.id;
        }
        if let Some(v) = physical.model().view_named("sp") {
            self.sp_view = v.id;
            self.sp_units = v.units.clone();
        }
        if let Some(v) = physical.model().view_named("nzcv") {
            self.nzcv_units = v.units.clone();
        }
        if let Some(v) = physical.model().view_named("pc") {
            self.pc_units = v.units.clone();
        }
        if let Some(v) = physical.model().view_named("x30") {
            self.x30_view = v.id;
            self.x30_units = v.units.clone();
        }
        self.fp_cache = vec![Aarch64FpSlot::default(); AARCH64_FP_CACHE_SIZE];
    }

    #[inline(always)]
    fn gpr64(&self, view: RegisterViewId) -> Option<u8> {
        let code = *self.gpr64_by_view.get(usize::from(view.0))?;
        (code != 255).then_some(code)
    }

    /// Zero-allocation structural comparison against canonical AArch64 template effects.
    #[inline]
    fn effects_match(
        &self,
        eff: &selected_instructions::MachineEncodedEffects,
        template: Aarch64FastTemplate,
        frame_store_bytes: u16,
    ) -> bool {
        use selected_instructions::{
            ImplicitMachineState, MachineEncodedControlEffect as Ctrl,
            MachineEncodedMemoryEffect as Mem, MachineEncodedStackEffect as Stack,
            MachineEncodedTrapBehavior as Trap,
        };
        if eff.implicit_state != ImplicitMachineState::None
            || eff.stack != Stack::UnchangedV1
            || !eff.implicit_unit_clobbers.is_empty()
        {
            return false;
        }
        match template {
            Aarch64FastTemplate::Read0Write1 => {
                eff.external_operand_reads == [0]
                    && eff.external_operand_writes == [1]
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Write0 => {
                eff.external_operand_reads.is_empty()
                    && eff.external_operand_writes == [0]
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Read01Write2 => {
                eff.external_operand_reads == [0, 1]
                    && eff.external_operand_writes == [2]
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Compare0 => {
                eff.external_operand_reads == [0]
                    && eff.external_operand_writes.is_empty()
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs == self.nzcv_units
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Compare01 => {
                eff.external_operand_reads == [0, 1]
                    && eff.external_operand_writes.is_empty()
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs == self.nzcv_units
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Return => {
                eff.external_operand_reads.is_empty()
                    && eff.external_operand_writes.is_empty()
                    && eff.implicit_unit_uses == self.x30_units
                    && eff.implicit_unit_defs == self.pc_units
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control
                        == Ctrl::ReturnIndirectRegisterV1 {
                            target: self.x30_view,
                        }
            }
            Aarch64FastTemplate::MemLoad8
            | Aarch64FastTemplate::MemLoad16
            | Aarch64FastTemplate::MemLoad32
            | Aarch64FastTemplate::MemLoad64 => {
                let byte_count: u16 =
                    1u16 << (template as u8 - Aarch64FastTemplate::MemLoad8 as u8);
                eff.external_operand_reads == [0]
                    && eff.external_operand_writes == [1]
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory
                        == Mem::ReadPointerV1 {
                            pointer_operand: 0,
                            byte_count,
                        }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::MemStore => {
                eff.external_operand_reads == [0, 1]
                    && eff.external_operand_writes.is_empty()
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::WritePointerV1 { pointer_operand: 0 }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::FrameLoad8
            | Aarch64FastTemplate::FrameLoad16
            | Aarch64FastTemplate::FrameLoad32
            | Aarch64FastTemplate::FrameLoad64 => {
                let byte_count: u16 =
                    1u16 << (template as u8 - Aarch64FastTemplate::FrameLoad8 as u8);
                eff.external_operand_reads.is_empty()
                    && eff.external_operand_writes == [0]
                    && eff.implicit_unit_uses == self.sp_units
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory
                        == Mem::ReadFrameStorageV1 {
                            stack_pointer: self.sp_view,
                            byte_count,
                        }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::FrameStore => {
                eff.external_operand_reads == [0]
                    && eff.external_operand_writes == [1]
                    && eff.implicit_unit_uses == self.sp_units
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory
                        == Mem::WriteFrameStorageV1 {
                            stack_pointer: self.sp_view,
                            byte_count: frame_store_bytes,
                        }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::FrameAddress => {
                eff.external_operand_reads.is_empty()
                    && eff.external_operand_writes == [0]
                    && eff.implicit_unit_uses == self.sp_units
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Cset => {
                eff.external_operand_reads.is_empty()
                    && eff.external_operand_writes == [0]
                    && eff.implicit_unit_uses == self.nzcv_units
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::Csel => {
                eff.external_operand_reads == [0, 1]
                    && eff.external_operand_writes == [2]
                    && eff.implicit_unit_uses == self.nzcv_units
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::NoneV1
                    && eff.trap == Trap::NeverV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::MemLoadPair => {
                eff.external_operand_reads == [0]
                    && eff.external_operand_writes == [1, 2]
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory
                        == Mem::ReadPointerV1 {
                            pointer_operand: 0,
                            byte_count: 16,
                        }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
            Aarch64FastTemplate::MemStorePair => {
                eff.external_operand_reads == [0, 1, 2]
                    && eff.external_operand_writes.is_empty()
                    && eff.implicit_unit_uses.is_empty()
                    && eff.implicit_unit_defs.is_empty()
                    && eff.memory == Mem::WritePointerV1 { pointer_operand: 0 }
                    && eff.trap == Trap::MayArchitecturalFaultV1
                    && eff.control == Ctrl::FallThroughV1
            }
        }
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn verify_and_intern(
        &mut self,
        store: &mut SelectedFormEncodedRowStore,
        template: Aarch64FastTemplate,
        frame_store_bytes: u16,
        alternative: &Arc<selected_instructions::MachineAlternative>,
        reads: &[RegisterViewId],
        writes: &[RegisterViewId],
        r0: u8,
        r1: u8,
        r2: u8,
        mismatch_error: Error,
    ) -> Result<SelectedFormDecodedFootprintHandle, Error> {
        let v_slot: u8 = if matches!(template, Aarch64FastTemplate::FrameStore) {
            match frame_store_bytes {
                1 => 21,
                2 => 22,
                4 => 23,
                8 => 24,
                _ => 25,
            }
        } else {
            template as u8
        };
        let ptr = Arc::as_ptr(alternative) as usize;
        let val_idx = ((ptr >> 5) ^ usize::from(v_slot)) & AARCH64_VAL_CACHE_MASK;
        let cached = self.validated[val_idx];
        if cached.0 != ptr || cached.1 != v_slot {
            if !self.effects_match(&alternative.encoded, template, frame_store_bytes) {
                return Err(mismatch_error);
            }
            self.validated[val_idx] = (ptr, v_slot);
        }
        // Pack `(v_slot + 1, r0, r1, r2)` into a guaranteed non-zero key.
        let key = ((u64::from(v_slot) + 1) << 24)
            | (u64::from(r0) << 16)
            | (u64::from(r1) << 8)
            | u64::from(r2);
        let idx =
            ((key.wrapping_mul(0x9e37_79b9_7f4a_7c15)) >> 52) as usize & AARCH64_FP_CACHE_MASK;
        let slot = self.fp_cache[idx];
        if slot.key == key {
            return Ok(slot.handle);
        }
        let handle = store.intern_footprint_parts(reads, writes, &alternative.encoded);
        self.fp_cache[idx] = Aarch64FpSlot { key, handle };
        Ok(handle)
    }
}

#[inline(always)]
fn aarch64_add_sub_field(value: semantic_vocabulary::IntegerValue) -> Option<u16> {
    let semantic_vocabulary::IntegerValue::Unsigned(bits) = value else {
        return None;
    };
    u64::try_from(bits)
        .ok()
        .and_then(target_aarch64::form_effects::add_sub_immediate_field)
}

#[inline(always)]
const fn aarch64_select_cond(condition: selected_instructions::SelectI64Condition) -> u8 {
    use selected_instructions::SelectI64Condition as C;
    match condition {
        C::Equal => 0x0,
        C::NotEqual => 0x1,
        C::U64LessThan => 0x3,
        C::I64LessThan => 0xb,
        C::U64GreaterOrEqual => 0x2,
        C::I64GreaterOrEqual => 0xa,
        C::U64LessOrEqual => 0x9,
        C::I64LessOrEqual => 0xd,
        C::U64GreaterThan => 0x8,
        C::I64GreaterThan => 0xc,
    }
}

#[inline(always)]
const fn aarch64_shifted_register_bits(
    direction: selected_instructions::ShiftDirection,
    shift: u8,
) -> u32 {
    let kind = match direction {
        selected_instructions::ShiftDirection::Left => 0u32,
        selected_instructions::ShiftDirection::RightUnsigned => 1,
        selected_instructions::ShiftDirection::RightSigned => 2,
    };
    (kind << 22) | ((shift as u32) << 10)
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
            aarch64: Aarch64FastState::new(),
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
                    Kind::Load64Frame { .. }
                    | Kind::LoadFloat64Frame { .. }
                    | Kind::StoreFloat64Frame { .. }
                    | Kind::FrameAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        unreachable!()
                    }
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
                    Kind::LoadPacked { .. }
                    | Kind::StorePacked { .. }
                    | Kind::ByteViewAddress
                    | Kind::Load8Indexed
                    | Kind::Load16Indexed
                    | Kind::Load32Indexed
                    | Kind::Load64Indexed
                    | Kind::LoadIndexed { .. }
                    | Kind::StoreIndexed { .. }
                    | Kind::CompareMemI64 { .. }
                    | Kind::CompareMemI64Immediate { .. }
                    | Kind::AddMemI64 { .. }
                    | Kind::Load64Pair { .. }
                    | Kind::Store64Pair { .. }
                    | Kind::Store64 { .. }
                    | Kind::ImageAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        unreachable!()
                    }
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
                    Kind::LoadPacked { .. }
                    | Kind::StorePacked { .. }
                    | Kind::Store { .. }
                    | Kind::ByteViewAddress
                    | Kind::Load8Indexed
                    | Kind::Load16Indexed
                    | Kind::Load32Indexed
                    | Kind::Load64Indexed
                    | Kind::LoadIndexed { .. }
                    | Kind::StoreIndexed { .. }
                    | Kind::CompareMemI64 { .. }
                    | Kind::CompareMemI64Immediate { .. }
                    | Kind::AddMemI64 { .. }
                    | Kind::Load64Pair { .. }
                    | Kind::Store64Pair { .. }
                    | Kind::Store64 { .. }
                    | Kind::ImageAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        unreachable!()
                    }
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
                    Kind::InvokeNoNormal { .. }
                    | Kind::TailCall { .. }
                    | Kind::HostedExitProcessI32
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::CallUnit { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::CallScalar { .. }
                    | Kind::NormalizedForeignCall { .. }
                    | Kind::CallAggregate { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        unreachable!()
                    }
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

            Kind::InvokeNoNormal { .. }
            | Kind::TailCall { .. }
            | Kind::RegisterAccess { .. }
            | Kind::InstalledInterruptCpuCheck { .. }
            | Kind::InstalledInterruptTaskCommit { .. }
            | Kind::InstalledInterruptTablePublication { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence
            | Kind::AtomicAccess { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::ScalarFloatBinaryReg { .. }
            | Kind::ScalarFloatUnaryReg { .. }
            | Kind::ScalarFloatCompareReg { .. }
            | Kind::CopyFloat64
            | Kind::ScalarFloatCompareFlags { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::Crash
            | Kind::PrivilegedCrash
            | Kind::PackedLoadI16x4ZeroExtend
            | Kind::PackedAesEncryptRound
            | Kind::PackedAesEncryptLastRound
            | Kind::PackedAesDecryptRound
            | Kind::PackedAesDecryptLastRound
            | Kind::PackedSha256Message1
            | Kind::PackedSha256Message2
            | Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedInsertHigh256Of512Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedAddF32x16
            | Kind::PackedMulF32x16
            | Kind::PackedUsdotAddU8I8x64ToI32x16
            | Kind::Vpternlogd128 { .. }
            | Kind::Vpternlogd256 { .. }
            | Kind::Vpternlogd512 { .. }
            | Kind::PackedFmaF32x16
            | Kind::PackedSha256Rounds2
            | Kind::PackedDeinterleave3U8x16
            | Kind::PackedInterleave3U8x16
            | Kind::PackedDeinterleave4U8x16
            | Kind::PackedInterleave4U8x16
            | Kind::PackedInterleave4U8x8
            | Kind::PackedCmpEqU8x16
            | Kind::PackedMovemaskU8x16
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedStore128Streaming { .. }
            | Kind::PackedUsdotAddU8I8x16ToI32x4
            | Kind::PackedLoad64ZeroExtend { .. }
            | Kind::PackedStore64 { .. }
            | Kind::PackedLoad32ZeroExtend { .. }
            | Kind::PackedStore32 { .. }
            | Kind::PackedLoad32ZeroExtendIndexed
            | Kind::PackedLoad32ScaledIndexed { .. }
            | Kind::PackedStore32Indexed
            | Kind::PackedLoad64ZeroExtendIndexed { .. }
            | Kind::PackedLoad128Indexed { .. }
            | Kind::PackedStore128Indexed { .. }
            | Kind::PackedLoad256Indexed { .. }
            | Kind::PackedStore256Indexed { .. }
            | Kind::PackedStore64Indexed { .. }
            | Kind::PackedLoad128Pair { .. }
            | Kind::PackedStore128Pair { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedFromGpr64ZeroExtend
            | Kind::PackedBroadcastGpr { .. }
            | Kind::PackedToGpr64
            | Kind::PackedHighToGpr64
            | Kind::PackedLaneToGpr { .. }
            | Kind::PackedMovemaskU8x16Reg
            | Kind::PackedMovemaskU8x32Reg
            | Kind::PackedMovemaskU32x4Reg
            | Kind::PackedMovemaskU64x2Reg
            | Kind::Float64ToVector128
            | Kind::Vector128ToFloat64
            | Kind::MaterializeScalarFloatImmediate { .. }
            | Kind::PackedFromGpr64Pair
            | Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
            | Kind::PackedShuffleI16x8Reg { .. }
            | Kind::PackedWidenU8x8ToI16x8Reg
            | Kind::PackedWidenHighU8x16ToI16x8Reg
            | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAddU32x4Reg
            | Kind::PackedUdotU8x16ToU32x4Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedClmulStepU64x2Reg
            | Kind::PackedClmulXorU64x2Reg
            | Kind::PackedAddF32x4Reg
            | Kind::PackedSubF32x4Reg
            | Kind::PackedMulF32x4Reg
            | Kind::PackedFmaF32x4Reg
            | Kind::PackedFmaF64x2Reg
            | Kind::PackedTableLookup2U8x16Reg
            | Kind::PackedAbsDiffI16x8Reg
            | Kind::PackedDifferenceReg { .. }
            | Kind::PackedBitSelectI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedTblU8x16Reg
            | Kind::PackedSanitizeTblIndicesU8x16Reg
            | Kind::PackedTblU8x16RawReg
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedMulI32x4Reg
            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenI16x4ToI32x4Reg
            | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
            | Kind::PackedNarrowI32x4ToI16x4WrappingReg
            | Kind::PackedSubI32x4Reg
            | Kind::PackedPackI32x4PairToI16x8SaturatingReg
            | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Kind::PackedWidenDupU8x4ToI16x8Reg
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenLowI16x8ToI32x4Reg
            | Kind::PackedWidenHighI16x8ToI32x4Reg
            | Kind::PackedCmpEqU8x16Reg
            | Kind::PackedCmpGtI8x16Reg
            | Kind::PackedBitAndU8x16Reg
            | Kind::PackedVexShiftLeftU32x4Reg { .. }
            | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedShiftLeftU32x4Reg { .. }
            | Kind::PackedShiftRightLogicalU32x4Reg { .. }
            | Kind::PackedShiftLeftI16x8Reg { .. }
            | Kind::PackedShiftRightLogicalI16x8Reg { .. }
            | Kind::PackedShiftLeftU64x2Reg { .. }
            | Kind::PackedShiftRightLogicalU64x2Reg { .. }
            | Kind::PackedShiftLeftBytesU8x16Reg { .. }
            | Kind::PackedShiftRightBytesU8x16Reg { .. }
            | Kind::PackedAlignRightBytesU8x16Reg { .. }
            | Kind::PackedShuffleU32x4Reg { .. }
            | Kind::PackedBitAndU32x4Reg
            | Kind::PackedBitAndNotU32x4Reg
            | Kind::PackedBitXorU32x4Reg
            | Kind::PackedBitOrU32x4Reg
            | Kind::PackedSubU8x16Reg
            | Kind::PackedMinU8x16Reg
            | Kind::PackedMaxU8x16Reg
            | Kind::PackedCmpEqU32x4Reg
            | Kind::PackedCmpGtI32x4Reg
            | Kind::PackedDivF32x4Reg
            | Kind::PackedAddF64x2Reg
            | Kind::PackedSubF64x2Reg
            | Kind::PackedMulF64x2Reg
            | Kind::PackedDivF64x2Reg
            | Kind::PackedMinF32x4Reg
            | Kind::PackedMaxF32x4Reg
            | Kind::PackedMinF64x2Reg
            | Kind::PackedMaxF64x2Reg
            | Kind::PackedNegF32x4Reg
            | Kind::PackedBitSelectF32x4Reg
            | Kind::PackedCmpEqF32x4Reg
            | Kind::PackedCmpLtF32x4Reg
            | Kind::PackedCmpLeF32x4Reg
            | Kind::PackedCmpEqF64x2Reg
            | Kind::PackedCmpLtF64x2Reg
            | Kind::PackedCmpLeF64x2Reg
            | Kind::PackedMulHighI16x8Reg
            | Kind::PackedMulHighRoundScaleI16x8Reg
            | Kind::PackedMulHighRoundScaleI16x8RawReg
            | Kind::PackedAddU64x2Reg
            | Kind::PackedSubU64x2Reg
            | Kind::PackedMaxI16x8Reg
            | Kind::PackedCmpEqI16x8Reg
            | Kind::PackedSaturatingAddU8x16Reg
            | Kind::PackedSaturatingSubU8x16Reg
            | Kind::PackedSaturatingAddI8x16Reg
            | Kind::PackedSaturatingSubI8x16Reg
            | Kind::PackedSaturatingAddI16x8Reg
            | Kind::PackedSaturatingSubI16x8Reg
            | Kind::PackedSaturatingAddU16x8Reg
            | Kind::PackedSaturatingSubU16x8Reg
            | Kind::PackedMinI8x16Reg
            | Kind::PackedMaxI8x16Reg
            | Kind::PackedMinU16x8Reg
            | Kind::PackedMaxU16x8Reg
            | Kind::PackedMinI32x4Reg
            | Kind::PackedMaxI32x4Reg
            | Kind::PackedMinU32x4Reg
            | Kind::PackedMaxU32x4Reg
            | Kind::PackedAvgU8x16Reg
            | Kind::PackedAvgU16x8Reg
            | Kind::PackedMulHighU16x8Reg
            | Kind::PackedMulAddWordsToI32x4Reg
            | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
            | Kind::PackedCmpEqU64x2Reg
            | Kind::PackedCmpGtI64x2Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAbsI8x16Reg
            | Kind::PackedAbsI32x4Reg
            | Kind::PackedSqrtF32x4Reg
            | Kind::PackedSqrtF64x2Reg
            | Kind::PackedConvertI32x4ToF32x4Reg
            | Kind::PackedConvertF16x4ToF32x4Reg
            | Kind::PackedConvertF32x4ToF16x4Reg
            | Kind::PackedConvertF32x4ToI32x4SaturatingReg
            | Kind::PackedMulAddI32x4Reg
            | Kind::PackedMulSubI32x4Reg
            | Kind::PackedMulAddI16x8Reg
            | Kind::PackedMulSubI16x8Reg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCopy128Reg
            | Kind::VZeroUpper
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStoreInteger512 { .. }
            | Kind::PackedLoad512 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedStore256 { .. }
            | Kind::PackedMaterializeZero256
            | Kind::PackedMaterializeZero512
            | Kind::PackedBroadcastGpr256 { .. }
            | Kind::PackedBroadcastLoad64To256 { .. }
            | Kind::PackedBroadcastLoad128To256 { .. }
            | Kind::PackedCopy512Reg
            | Kind::PackedCopy256Reg
            | Kind::PackedSplatF32x8Reg
            | Kind::PackedAddF32x8Reg
            | Kind::PackedSubF32x8Reg
            | Kind::PackedMulF32x8Reg
            | Kind::PackedFmaF32x8Reg
            | Kind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Kind::PackedUsdotAddU8I8x32ToI32x8Reg
            | Kind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | Kind::PackedConvertF16x8ToF32x8Reg
            | Kind::PackedConvertF32x8ToF16x8Reg
            | Kind::PackedHsumF32x8ToF32Reg
            | Kind::PackedAddI16x16Reg
            | Kind::PackedSubI16x16Reg
            | Kind::PackedMaddI16x16ToI32x8Reg
            | Kind::PackedAddI32x8Reg
            | Kind::PackedSubI32x8Reg
            | Kind::PackedMulI32x8Reg
            | Kind::PackedPackI32x8ToI16x16Reg
            | Kind::PackedNarrowI16x16ToU8x32Reg
            | Kind::PackedSraI16x16Reg { .. }
            | Kind::PackedSraI32x8Reg { .. }
            | Kind::PackedSllI32x8Reg { .. }
            | Kind::PackedMinI32x8Reg
            | Kind::PackedMaxI32x8Reg
            | Kind::PackedSrlI32x8Reg { .. }
            | Kind::PackedPermuteVarI32x8Reg
            | Kind::PackedMinI16x16Reg
            | Kind::PackedMaxI16x16Reg
            | Kind::PackedSllI16x16Reg { .. }
            | Kind::PackedSrlI16x16Reg { .. }
            | Kind::PackedMinF32x8Reg
            | Kind::PackedMaxF32x8Reg
            | Kind::PackedConvertF32x8ToI32x8SaturatingReg
            | Kind::PackedConvertI32x8ToF32x8Reg
            | Kind::PackedCmpGtI16x16Reg
            | Kind::PackedCmpF32x8Reg { .. }
            | Kind::PackedAndNotU8x32Reg
            | Kind::PackedAbsDiffI16x16Reg
            | Kind::PackedWidenU8x16ToI16x16Reg
            | Kind::PackedWidenI16x8ToI32x8Reg
            | Kind::PackedAddU8x32Reg
            | Kind::PackedSubU8x32Reg
            | Kind::PackedSaturatingAddU8x32Reg
            | Kind::PackedSaturatingSubU8x32Reg
            | Kind::PackedSaturatingAddI16x16Reg
            | Kind::PackedSaturatingSubI16x16Reg
            | Kind::PackedXorU8x32Reg
            | Kind::PackedAndU8x32Reg
            | Kind::PackedOrU8x32Reg
            | Kind::PackedSaturatingAddI8x32Reg
            | Kind::PackedSaturatingAddU16x16Reg
            | Kind::PackedSaturatingSubU16x16Reg
            | Kind::PackedCmpEqI16x16Reg
            | Kind::PackedAddI64x4Reg
            | Kind::PackedSubI64x4Reg
            | Kind::PackedCmpEqI64x4Reg
            | Kind::PackedCmpGtI64x4Reg
            | Kind::PackedSaturatingSubI8x32Reg
            | Kind::PackedMinI8x32Reg
            | Kind::PackedMaxI8x32Reg
            | Kind::PackedCmpGtI8x32Reg
            | Kind::PackedMinU8x32Reg
            | Kind::PackedShuffleBytesU8x32Reg
            | Kind::PackedMaxU8x32Reg
            | Kind::PackedEqualU8x32Reg
            | Kind::PackedUnpackLowWordsI16x16Reg
            | Kind::PackedUnpackHighWordsI16x16Reg
            | Kind::PackedPackInLanesI32x8ToI16x16Reg
            | Kind::PackedUnpackLowDoublewordsI16x16Reg
            | Kind::PackedUnpackHighDoublewordsI16x16Reg
            | Kind::PackedUnpackLowQuadwordsI16x16Reg
            | Kind::PackedUnpackHighQuadwordsI16x16Reg
            | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Kind::PackedBlendHalvesI256Reg
            | Kind::PackedInsertHigh128Of256Reg
            | Kind::PackedExtractLow128Of256Reg
            | Kind::PackedExtractHigh128Of256Reg
            | Kind::PackedWidenLowInLanesU8x32Reg
            | Kind::PackedWidenHighInLanesU8x32Reg
            | Kind::PackedMulI16x16Reg
            | Kind::PackedMulHighI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16RawReg
            | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
            | Kind::PackedAlignRightBytesU8x32Reg { .. }
            | Kind::PackedPermute2x128I16x16Reg { .. }
            | Kind::PackedWidenU8x8ToI32x8Reg
            | Kind::PackedUnpackLowBytesU8x32Reg
            | Kind::PackedUnpackHighBytesU8x32Reg
            | Kind::PackedUnpackLowBytesU8x16Reg
            | Kind::PackedUnpackHighBytesU8x16Reg
            | Kind::PackedConcatU8x8Reg
            | Kind::PackedWidenAddU8x8ToI16x8Reg
            | Kind::PackedWidenAddHighU8x16ToI16x8Reg
            | Kind::PackedWidenMulU8x8ToU16x8Reg
            | Kind::PackedWidenMulHighU8x16ToU16x8Reg
            | Kind::PackedWidenMulAddU8x8ToU16x8Reg
            | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Kind::PackedWidenMulI16x4ToI32x4Reg
            | Kind::PackedWidenMulHighI16x8ToI32x4Reg
            | Kind::PackedWidenMulAddI16x4ToI32x4Reg
            | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Kind::PackedWidenMulI32x2ToI64x2Reg
            | Kind::PackedWidenMulHighI32x4ToI64x2Reg
            | Kind::PackedWidenMulU32x2ToU64x2Reg
            | Kind::PackedWidenMulHighU32x4ToU64x2Reg
            | Kind::PackedWidenMulAddI32x2ToI64x2Reg
            | Kind::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Kind::PackedWidenMulAddU32x2ToU64x2Reg
            | Kind::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Kind::PackedUdotAddU8x16ToU32x4Reg
            | Kind::PackedSdotAddI8x16ToI32x4Reg
            | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
            | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCmpGeU16x8Reg
            | Kind::PackedCmpGtU16x8Reg
            | Kind::PackedSubHalvingU16x8Reg
            | Kind::PackedShiftLanesI16x8Reg
            | Kind::PackedShiftLanesU16x8Reg
            | Kind::PackedShiftLeftUniformI16x8Reg
            | Kind::PackedVexShiftLeftUniformI16x8Reg
            | Kind::PackedSseBinary128Reg { .. }
            | Kind::PackedSseUnary128Reg { .. }
            | Kind::PackedSseMaterializeZero
            | Kind::PackedSadU8x32Reg
            | Kind::PackedAbsI8x32Reg
            | Kind::PackedAbsI16x16Reg
            | Kind::PackedAbsI32x8Reg
            | Kind::PackedMinU16x16Reg
            | Kind::PackedMaxU16x16Reg
            | Kind::PackedMinU32x8Reg
            | Kind::PackedMaxU32x8Reg
            | Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedAbsF32x4Reg
            | Kind::PackedAbsF64x2Reg
            | Kind::PackedNegF64x2Reg
            | Kind::PackedReduceIntReg { .. }
            | Kind::PackedReduceFloatReg { .. }
            | Kind::PackedShuffleGeneralI16x8Reg { .. }
            | Kind::PackedDeinterleave3U8x16MemToRegs
            | Kind::PackedInterleave3U8x16RegsToMem
            | Kind::PackedDeinterleave4U8x16MemToRegs
            | Kind::PackedInterleave4U8x16RegsToMem
            | Kind::PackedInterleave4U8x8RegsToMem
            | Kind::StreamingCopy
            | Kind::ZeroBytes
            | Kind::VectorZeroBytes
            | Kind::LoadEncodedScalar
            | Kind::StoreEncodedScalar
            | Kind::ScanByteSequence { .. }
            | Kind::CompareByteSequences
            | Kind::LoadPacked { .. }
            | Kind::StorePacked { .. }
            | Kind::HostedExitProcessI32
            | Kind::HostedWriteByteI32 { .. }
            | Kind::Store { .. }
            | Kind::ByteViewAddress
            | Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed
            | Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }
            | Kind::CompareMemI64 { .. }
            | Kind::CompareMemI64Immediate { .. }
            | Kind::AddMemI64 { .. }
            | Kind::Load64Pair { .. }
            | Kind::Store64Pair { .. }
            | Kind::PackedLoad256Frame { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedStore256Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedLoad128FramePair { .. }
            | Kind::PackedStore128FramePair { .. }
            | Kind::LoadFloat64Frame { .. }
            | Kind::StoreFloat64Frame { .. }
            | Kind::CallUnit { .. }
            | Kind::CompareShiftedI64 { .. }
            | Kind::CompareShiftedI32 { .. }
            | Kind::TestShiftedI64 { .. }
            | Kind::TestShiftedI32 { .. }
            | Kind::ConditionalCompareI64 { .. }
            | Kind::ConditionalCompareI64Immediate { .. }
            | Kind::Float32ToBits
            | Kind::Float64ToBits
            | Kind::BitsToFloat32
            | Kind::BitsToFloat64
            | Kind::BranchIfNonZeroI64
            | Kind::BranchIfZeroI64
            | Kind::CallScalar { .. }
            | Kind::NormalizedForeignCall { .. }
            | Kind::CallAggregate { .. }
            | Kind::MaterializeBooleanEqual
            | Kind::MaterializeBooleanNotEqual
            | Kind::MaterializeBooleanU64LessThan
            | Kind::MaterializeBooleanI64LessThan
            | Kind::MaterializeBooleanU64LessOrEqual
            | Kind::MaterializeBooleanI64LessOrEqual
            | Kind::SelectTransformedI64 { .. }
            | Kind::SelectI64 { .. }
            | Kind::SaveFloatingControl { .. }
            | Kind::RestoreFloatingControl { .. }
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
        }
        Ok(false)
    }

    /// Fast zero-alloc encoding for hot canonical AArch64 instruction forms.
    /// Returns `Ok(true)` when handled, `Ok(false)` to fall back to `row_encoding::encode_row`.
    #[inline(always)]
    fn try_encode_aarch64_row(
        &mut self,
        target: NativeTarget,
        selected: &SelectedInstruction,
        machine: &PostAllocationMachineInstruction<'_>,
        physical: &ValidatedPhysicalRegisterModel,
        address: Option<ResolvedPhysicalAddress>,
    ) -> Option<Result<(), Error>> {
        self.aarch64.ensure_init(physical);
        let key = machine.alternative.key;
        let ops = machine.operands;

        // Emit 1..=4 AArch64 words directly into `self.encoded.bytes_buffer_mut()`.
        macro_rules! finish_aarch64_words {
            ($words:expr, $word_count:expr, $tpl:expr, $fs_bytes:expr, $reads:expr, $writes:expr, $r0:expr, $r1:expr, $r2:expr, $addr:expr, $mismatch:expr) => {{
                let byte_len = $word_count * 4;
                if let Err(err) = encoding_admission::validate_size(
                    selected.id,
                    machine.alternative.size,
                    byte_len,
                ) {
                    return Some(Err(err));
                }
                let handle = match self.aarch64.verify_and_intern(
                    &mut self.encoded,
                    $tpl,
                    $fs_bytes,
                    machine.alternative,
                    $reads,
                    $writes,
                    $r0,
                    $r1,
                    $r2,
                    $mismatch,
                ) {
                    Ok(handle) => handle,
                    Err(err) => return Some(Err(err)),
                };
                let buf = self.encoded.bytes_buffer_mut();
                let Ok(offset) = u32::try_from(buf.len()) else {
                    return Some(Err(Error::ArtifactMismatch));
                };
                for &word in &$words[..$word_count] {
                    buf.extend_from_slice(&word.to_le_bytes());
                }
                let state = SelectedFormEncodingState::Encoded;
                if let Err(err) = record_row_count(&mut self.counts, &state) {
                    return Some(Err(err));
                }
                let address_handle = $addr
                    .map(|value| self.encoded.push_address(value))
                    .unwrap_or_default();
                self.rows.push(SelectedFormEncodingRow {
                    instruction: selected.id,
                    alternative: key,
                    machine_disposition: SelectedFormMachineDisposition::RetainedV1,
                    state,
                    address: address_handle,
                    code: SelectedFormEncodedByteSpan {
                        offset,
                        byte_count: byte_len as u32,
                    },
                    footprint: handle,
                });
                return Some(Ok(()));
            }};
        }

        match selected.kind {
            // --- Deferred control flow ---
            Kind::Jump
            | Kind::ConditionalBranchNonZero
            | Kind::ConditionalBranchZero
            | Kind::BranchIfNonZeroI64
            | Kind::BranchIfZeroI64
            | Kind::ConditionalBranchU64LessThan
            | Kind::ConditionalBranchI64LessThan
            | Kind::ConditionalBranchU64GreaterOrEqual
            | Kind::ConditionalBranchI64GreaterOrEqual
            | Kind::ConditionalBranchU64LessOrEqual
            | Kind::ConditionalBranchU64GreaterThan => {
                if address.is_some() {
                    return None;
                }
                let alternatives =
                    match self
                        .control_forms
                        .get_or_encode(target, selected.kind, machine, physical)
                    {
                        Ok(alternatives) => alternatives,
                        Err(err) => return Some(Err(err)),
                    };
                let state = SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    alternatives,
                };
                if let Err(err) = self.push_pending_row(selected.id, key, state, None) {
                    return Some(Err(err));
                }
                return Some(Ok(()));
            }

            // --- CopyI64 ---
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
                    return None;
                }
                let (Some(src), Some(dst)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let (words, count) = if src == dst {
                    ([0u32; 1], 0usize)
                } else {
                    (
                        [0xaa00_03e0 | (u32::from(src) << 16) | u32::from(dst)],
                        1usize,
                    )
                };
                finish_aarch64_words!(
                    words,
                    count,
                    Aarch64FastTemplate::Read0Write1,
                    0,
                    &[ops[0].view],
                    &[ops[1].view],
                    src,
                    dst,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- MaterializeI64 ---
            Kind::MaterializeI64 { value } => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::MaterializeI64,
                            variant: 0,
                        })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return None;
                }
                let dst = self.aarch64.gpr64(ops[0].view)?;
                let bits = match value {
                    semantic_vocabulary::IntegerValue::Signed(raw) => {
                        let Ok(s) = i64::try_from(raw) else {
                            return None;
                        };
                        s as u64
                    }
                    semantic_vocabulary::IntegerValue::Unsigned(raw) => {
                        let Ok(u) = u64::try_from(raw) else {
                            return None;
                        };
                        u
                    }
                };
                let mut words = [0u32; 4];
                let recipe =
                    selected_instructions::instructions::aarch64_materialization(bits, dst);
                let count = match recipe {
                    selected_instructions::instructions::Aarch64Materialization::Logical {
                        field,
                        is_32_bit,
                        patches,
                    } => {
                        let op = if is_32_bit { 0x3200_03e0 } else { 0xb200_03e0 };
                        words[0] = op | (field << 10) | u32::from(dst);
                        let mut emitted = 1usize;
                        for halfword in 0..4u8 {
                            if patches & (1 << halfword) != 0 {
                                let chunk = (bits >> (16 * halfword)) as u16;
                                words[emitted] = 0xf280_0000
                                    | (u32::from(halfword) << 21)
                                    | (u32::from(chunk) << 5)
                                    | u32::from(dst);
                                emitted += 1;
                            }
                        }
                        emitted
                    }
                    selected_instructions::instructions::Aarch64Materialization::Invert32 {
                        immediate,
                        halfword,
                        patches,
                    } => {
                        words[0] = (0x9280_0000
                            | (u32::from(halfword) << 21)
                            | (u32::from(immediate) << 5)
                            | u32::from(dst))
                            & !(1 << 31);
                        let mut emitted = 1usize;
                        for hw in 0..4u8 {
                            if patches & (1 << hw) != 0 {
                                let chunk = (bits >> (16 * hw)) as u16;
                                words[emitted] = 0xf280_0000
                                    | (u32::from(hw) << 21)
                                    | (u32::from(chunk) << 5)
                                    | u32::from(dst);
                                emitted += 1;
                            }
                        }
                        emitted
                    }
                    selected_instructions::instructions::Aarch64Materialization::Wide {
                        inverted,
                        ..
                    } => {
                        let default_chunk = if inverted { u16::MAX } else { 0 };
                        let mut emitted = 0usize;
                        for hw in 0..4u8 {
                            let chunk = (bits >> (16 * hw)) as u16;
                            if chunk == default_chunk {
                                continue;
                            }
                            words[emitted] = if emitted > 0 {
                                0xf280_0000
                                    | (u32::from(hw) << 21)
                                    | (u32::from(chunk) << 5)
                                    | u32::from(dst)
                            } else if inverted {
                                0x9280_0000
                                    | (u32::from(hw) << 21)
                                    | (u32::from(!chunk) << 5)
                                    | u32::from(dst)
                            } else {
                                0xd280_0000
                                    | (u32::from(hw) << 21)
                                    | (u32::from(chunk) << 5)
                                    | u32::from(dst)
                            };
                            emitted += 1;
                        }
                        if emitted == 0 {
                            words[0] =
                                (if inverted { 0x9280_0000 } else { 0xd280_0000 }) | u32::from(dst);
                            emitted = 1;
                        }
                        emitted
                    }
                };
                finish_aarch64_words!(
                    words,
                    count,
                    Aarch64FastTemplate::Write0,
                    0,
                    &[],
                    &[ops[0].view],
                    dst,
                    0,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- ReturnUnit / ReturnScalar ---
            Kind::ReturnUnit | Kind::ReturnScalar => {
                if address.is_some() {
                    return None;
                }
                let expected_family = if matches!(selected.kind, Kind::ReturnUnit) {
                    if !ops.is_empty() {
                        return None;
                    }
                    Family::ReturnUnit
                } else {
                    if ops.len() != 1 || ops[0].operand != 0 || ops[0].view != self.aarch64.x0_view
                    {
                        return None;
                    }
                    Family::ReturnScalar
                };
                if key
                    != (MachineAlternativeKey {
                        family: expected_family,
                        variant: 0,
                    })
                {
                    return None;
                }
                let words = [0xd65f_03c0u32];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Return,
                    0,
                    &[],
                    &[],
                    0,
                    0,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Core 3-register ALU ---
            Kind::WrappingAddI64
            | Kind::ExactAddI64 { .. }
            | Kind::ByteViewAddress
            | Kind::WrappingSubtractI64
            | Kind::ExactSubtractI64 { .. }
            | Kind::BitwiseAndI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseXorI64
            | Kind::WrappingMultiplyI64
            | Kind::ExactMultiplyI64 { .. } => {
                if address.is_some()
                    || ops.len() != 3
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[2].operand != 2
                {
                    return None;
                }
                let (family, opcode) = match selected.kind {
                    Kind::WrappingAddI64 => (Family::WrappingAddI64, 0x8b00_0000u32),
                    Kind::ExactAddI64 { .. } => (Family::ExactAddI64, 0x8b00_0000),
                    Kind::ByteViewAddress => (Family::ByteViewAddress, 0x8b00_0000),
                    Kind::WrappingSubtractI64 => (Family::WrappingSubtractI64, 0xcb00_0000),
                    Kind::ExactSubtractI64 { .. } => (Family::ExactSubtractI64, 0xcb00_0000),
                    Kind::BitwiseAndI64 => (Family::BitwiseAndI64, 0x8a00_0000),
                    Kind::BitwiseOrI64 => (Family::BitwiseOrI64, 0xaa00_0000),
                    Kind::BitwiseXorI64 => (Family::BitwiseXorI64, 0xca00_0000),
                    Kind::WrappingMultiplyI64 => (Family::WrappingMultiplyI64, 0x9b00_7c00),
                    Kind::ExactMultiplyI64 { .. } => (Family::ExactMultiplyI64, 0x9b00_7c00),
                    Kind::LoadPacked { .. }
                    | Kind::StorePacked { .. }
                    | Kind::Store { .. }
                    | Kind::AddressOffset { .. }
                    | Kind::MultiplyAddI64
                    | Kind::Load8Indexed
                    | Kind::Load16Indexed
                    | Kind::Load32Indexed
                    | Kind::Load64Indexed
                    | Kind::LoadIndexed { .. }
                    | Kind::StoreIndexed { .. }
                    | Kind::CompareMemI64 { .. }
                    | Kind::CompareMemI64Immediate { .. }
                    | Kind::AddMemI64 { .. }
                    | Kind::Load64 { .. }
                    | Kind::Load64Pair { .. }
                    | Kind::Store64Pair { .. }
                    | Kind::Load8 { .. }
                    | Kind::Load16 { .. }
                    | Kind::Load32 { .. }
                    | Kind::Store64 { .. }
                    | Kind::ImageAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::MultiplyHighU64
                    | Kind::MultiplyHighI64
                    | Kind::SaturatingAdd { .. }
                    | Kind::SaturatingSubtract { .. }
                    | Kind::SaturatingMultiply { .. }
                    | Kind::TrappingInteger { .. }
                    | Kind::CopyI64
                    | Kind::Bmi1AndnI64
                    | Kind::Bmi1BlsrI64
                    | Kind::Bmi2BzhiU64
                    | Kind::BitwiseNotI64
                    | Kind::ExactAddI64Immediate { .. }
                    | Kind::ExactMultiplyI64Immediate { .. }
                    | Kind::WrappingMultiplyI64Immediate { .. }
                    | Kind::ExactSubtractI64Immediate { .. }
                    | Kind::WrappingSubtractI64Immediate { .. }
                    | Kind::BitwiseAndI64Mask { .. }
                    | Kind::WrappingAddI64Immediate { .. }
                    | Kind::BitwiseAndI64Immediate { .. }
                    | Kind::BitwiseOrI64Immediate { .. }
                    | Kind::BitwiseXorI64Immediate { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(division) => return None,
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let (Some(r0), Some(r1), Some(r2)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                    self.aarch64.gpr64(ops[2].view),
                ) else {
                    return None;
                };
                let words = [opcode | (u32::from(r1) << 16) | (u32::from(r0) << 5) | u32::from(r2)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Read01Write2,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[ops[2].view],
                    r0,
                    r1,
                    r2,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Core 2-reg immediate Add/Sub, Extends, Shifts ---
            Kind::ExactAddI64Immediate { .. }
            | Kind::ExactSubtractI64Immediate { .. }
            | Kind::WrappingAddI64Immediate { .. }
            | Kind::WrappingSubtractI64Immediate { .. }
            | Kind::ZeroExtendU8
            | Kind::ZeroExtendU16
            | Kind::ZeroExtendU32
            | Kind::SignExtendI8
            | Kind::SignExtendI16
            | Kind::SignExtendI32
            | Kind::ShiftLeftI64Immediate { .. }
            | Kind::ShiftRightU64Immediate { .. }
            | Kind::ShiftRightI64Immediate { .. } => {
                if address.is_some() || ops.len() != 2 || ops[0].operand != 0 || ops[1].operand != 1
                {
                    return None;
                }
                let (Some(r0), Some(r1)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let (family, word) = match selected.kind {
                    Kind::ExactAddI64Immediate { immediate, .. } => {
                        let field = aarch64_add_sub_field(immediate)?;
                        (
                            Family::ExactAddI64Immediate,
                            0x9100_0000
                                | (u32::from(field) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::ExactSubtractI64Immediate { immediate, .. } => {
                        let field = aarch64_add_sub_field(immediate)?;
                        (
                            Family::ExactSubtractI64Immediate,
                            0xd100_0000
                                | (u32::from(field) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::WrappingAddI64Immediate { offset } => {
                        let opcode = if offset < 0 {
                            0xd100_0000u32
                        } else {
                            0x9100_0000u32
                        };
                        let field = target_aarch64::form_effects::add_sub_immediate_field(
                            u64::from(offset.unsigned_abs()),
                        )?;
                        (
                            Family::WrappingAddI64Immediate,
                            opcode
                                | (u32::from(field) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::WrappingSubtractI64Immediate { immediate } => {
                        let field = aarch64_add_sub_field(immediate)?;
                        (
                            Family::WrappingSubtractI64Immediate,
                            0xd100_0000
                                | (u32::from(field) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::ZeroExtendU8 => (
                        Family::ZeroExtendU8,
                        0xd340_1c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::ZeroExtendU16 => (
                        Family::ZeroExtendU16,
                        0xd340_3c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::ZeroExtendU32 => (
                        Family::ZeroExtendU32,
                        0xd340_7c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::SignExtendI8 => (
                        Family::SignExtendI8,
                        0x9340_1c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::SignExtendI16 => (
                        Family::SignExtendI16,
                        0x9340_3c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::SignExtendI32 => (
                        Family::SignExtendI32,
                        0x9340_7c00 | (u32::from(r0) << 5) | u32::from(r1),
                    ),
                    Kind::ShiftLeftI64Immediate { shift } if (1..=63).contains(&shift) => {
                        let immr = u32::from(64 - shift);
                        let imms = u32::from(63 - shift);
                        (
                            Family::ShiftLeftI64Immediate,
                            0xd340_0000
                                | (immr << 16)
                                | (imms << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::ShiftRightU64Immediate { shift } if (1..=63).contains(&shift) => (
                        Family::ShiftRightU64Immediate,
                        0xd340_fc00
                            | (u32::from(shift) << 16)
                            | (u32::from(r0) << 5)
                            | u32::from(r1),
                    ),
                    Kind::ShiftRightI64Immediate { shift } if (1..=63).contains(&shift) => (
                        Family::ShiftRightI64Immediate,
                        0x9340_fc00
                            | (u32::from(shift) << 16)
                            | (u32::from(r0) << 5)
                            | u32::from(r1),
                    ),
                    Kind::MultiplyAddI64
                    | Kind::MaterializeI64 { .. }
                    | Kind::MultiplyHighU64
                    | Kind::MultiplyHighI64
                    | Kind::SaturatingAdd { .. }
                    | Kind::SaturatingSubtract { .. }
                    | Kind::SaturatingMultiply { .. }
                    | Kind::TrappingInteger { .. }
                    | Kind::WrappingAddI64
                    | Kind::WrappingSubtractI64
                    | Kind::WrappingMultiplyI64
                    | Kind::CopyI64
                    | Kind::ExtendIntegerWord(_)
                    | Kind::ExactAddI64 { .. }
                    | Kind::ExactSubtractI64 { .. }
                    | Kind::ExactMultiplyI64 { .. }
                    | Kind::ExactMultiplyI64Immediate { .. }
                    | Kind::WrappingMultiplyI64Immediate { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division) => return None,
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let words = [word];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Read0Write1,
                    0,
                    &[ops[0].view],
                    &[ops[1].view],
                    r0,
                    r1,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- CompareI64Zero / CompareI64Immediate / CompareI64 ---
            Kind::CompareI64Zero | Kind::CompareI64Immediate { .. } => {
                if address.is_some() || ops.len() != 1 || ops[0].operand != 0 {
                    return None;
                }
                let (family, field) = match selected.kind {
                    Kind::CompareI64Zero => (Family::CompareI64Zero, 0u16),
                    Kind::CompareI64Immediate { immediate } => {
                        let f = aarch64_add_sub_field(immediate)?;
                        (Family::CompareI64Immediate, f)
                    }
                    Kind::CompareI64
                    | Kind::CompareShiftedI64 { .. }
                    | Kind::CompareShiftedI32 { .. }
                    | Kind::TestShiftedI64 { .. }
                    | Kind::TestShiftedI32 { .. }
                    | Kind::ConditionalCompareI64 { .. }
                    | Kind::ConditionalCompareI64Immediate { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::MaterializeBooleanEqual
                    | Kind::MaterializeBooleanNotEqual
                    | Kind::MaterializeBooleanU64LessThan
                    | Kind::MaterializeBooleanI64LessThan
                    | Kind::MaterializeBooleanU64LessOrEqual
                    | Kind::MaterializeBooleanI64LessOrEqual
                    | Kind::SelectTransformedI64 { .. }
                    | Kind::SelectI64 { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let r0 = self.aarch64.gpr64(ops[0].view)?;
                let words = [0xf100_001f | (u32::from(field) << 10) | (u32::from(r0) << 5)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Compare0,
                    0,
                    &[ops[0].view],
                    &[],
                    r0,
                    0,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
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
                    return None;
                }
                let (Some(r0), Some(r1)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let words = [0xeb00_001f | (u32::from(r1) << 16) | (u32::from(r0) << 5)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Compare01,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[],
                    r0,
                    r1,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Ordinary memory loads (Load8/16/32/64) ---
            Kind::Load8 { byte_offset }
            | Kind::Load16 { byte_offset }
            | Kind::Load32 { byte_offset }
            | Kind::Load64 { byte_offset } => {
                let addr = address?;
                if addr.symbolic.form()
                    != post_allocation_machine::instructions::AddressForm::Memory
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return None;
                }
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                let (family, width, opcode, tpl) = match selected.kind {
                    Kind::Load8 { .. } => (
                        Family::Load8,
                        1u32,
                        0x3940_0000u32,
                        Aarch64FastTemplate::MemLoad8,
                    ),
                    Kind::Load16 { .. } => (
                        Family::Load16,
                        2,
                        0x7940_0000,
                        Aarch64FastTemplate::MemLoad16,
                    ),
                    Kind::Load32 { .. } => (
                        Family::Load32,
                        4,
                        0xb940_0000,
                        Aarch64FastTemplate::MemLoad32,
                    ),
                    Kind::Load64 { .. } => (
                        Family::Load64,
                        8,
                        0xf940_0000,
                        Aarch64FastTemplate::MemLoad64,
                    ),
                    Kind::LoadPacked { .. }
                    | Kind::StorePacked { .. }
                    | Kind::Store { .. }
                    | Kind::AddressOffset { .. }
                    | Kind::ByteViewAddress
                    | Kind::Load8Indexed
                    | Kind::Load16Indexed
                    | Kind::Load32Indexed
                    | Kind::Load64Indexed
                    | Kind::LoadIndexed { .. }
                    | Kind::StoreIndexed { .. }
                    | Kind::CompareMemI64 { .. }
                    | Kind::CompareMemI64Immediate { .. }
                    | Kind::AddMemI64 { .. }
                    | Kind::Load64Pair { .. }
                    | Kind::Store64Pair { .. }
                    | Kind::Store64 { .. }
                    | Kind::ImageAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if byte_offset != disp
                    || !disp.is_multiple_of(width)
                    || disp / width > 4095
                    || key != (MachineAlternativeKey { family, variant: 0 })
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let (Some(base), Some(dst)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let words =
                    [opcode | ((disp / width) << 10) | (u32::from(base) << 5) | u32::from(dst)];
                finish_aarch64_words!(
                    words,
                    1,
                    tpl,
                    0,
                    &[ops[0].view],
                    &[ops[1].view],
                    base,
                    dst,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- Ordinary memory stores (Store { byte_offset, byte_size }) ---
            Kind::Store {
                byte_offset,
                byte_size,
            } => {
                let addr = address?;
                if addr.symbolic.form()
                    != post_allocation_machine::instructions::AddressForm::Memory
                    || key
                        != (MachineAlternativeKey {
                            family: Family::Store,
                            variant: 0,
                        })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return None;
                }
                let opcode = match byte_size {
                    1 => 0x3900_0000u32,
                    2 => 0x7900_0000,
                    4 => 0xb900_0000,
                    8 => 0xf900_0000,
                    _ => return None,
                };
                let scale = u32::from(byte_size);
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                if byte_offset != disp
                    || !disp.is_multiple_of(scale)
                    || disp / scale > 4095
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let (Some(base), Some(val)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let words =
                    [opcode | ((disp / scale) << 10) | (u32::from(base) << 5) | u32::from(val)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::MemStore,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[],
                    base,
                    val,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- Frame loads (Load8/16/32/64Frame) ---
            Kind::Load8Frame { slot, .. }
            | Kind::Load16Frame { slot, .. }
            | Kind::Load32Frame { slot, .. }
            | Kind::Load64Frame { slot, .. } => {
                let addr = address?;
                if addr.symbolic.form() != post_allocation_machine::instructions::AddressForm::Frame
                    || addr.frame_alignment_bytes != 1
                    || matches!(
                        slot,
                        selected_instructions::FrameStorageSlotId::ActivationBase
                    )
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return None;
                }
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                let (family, scale, opcode, tpl) = match selected.kind {
                    Kind::Load8Frame { .. } => (
                        Family::Load8Frame,
                        1u32,
                        0x3940_0000u32,
                        Aarch64FastTemplate::FrameLoad8,
                    ),
                    Kind::Load16Frame { .. } => (
                        Family::Load16Frame,
                        2,
                        0x7940_0000,
                        Aarch64FastTemplate::FrameLoad16,
                    ),
                    Kind::Load32Frame { .. } => (
                        Family::Load32Frame,
                        4,
                        0xb940_0000,
                        Aarch64FastTemplate::FrameLoad32,
                    ),
                    Kind::Load64Frame { .. } => (
                        Family::Load64Frame,
                        8,
                        0xf940_0000,
                        Aarch64FastTemplate::FrameLoad64,
                    ),
                    Kind::Store8Frame { .. }
                    | Kind::Store16Frame { .. }
                    | Kind::Store32Frame { .. }
                    | Kind::LoadFloat64Frame { .. }
                    | Kind::StoreFloat64Frame { .. }
                    | Kind::FrameAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if !disp.is_multiple_of(scale)
                    || disp / scale > 4095
                    || key != (MachineAlternativeKey { family, variant: 0 })
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let dst = self.aarch64.gpr64(ops[0].view)?;
                let words = [opcode | ((disp / scale) << 10) | (31u32 << 5) | u32::from(dst)];
                finish_aarch64_words!(
                    words,
                    1,
                    tpl,
                    0,
                    &[],
                    &[ops[0].view],
                    dst,
                    0,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- Frame stores (Store64, Store8/16/32Frame) ---
            Kind::Store64 { slot, .. }
            | Kind::Store8Frame { slot, .. }
            | Kind::Store16Frame { slot, .. }
            | Kind::Store32Frame { slot, .. } => {
                let addr = address?;
                if addr.symbolic.form() != post_allocation_machine::instructions::AddressForm::Frame
                    || addr.frame_alignment_bytes != 1
                    || matches!(
                        slot,
                        selected_instructions::FrameStorageSlotId::ActivationBase
                            | selected_instructions::FrameStorageSlotId::Incoming { .. }
                    )
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return None;
                }
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                let (family, scale, opcode) = match selected.kind {
                    Kind::Store8Frame { .. } => (Family::Store8Frame, 1u32, 0x3900_0000u32),
                    Kind::Store16Frame { .. } => (Family::Store16Frame, 2, 0x7900_0000),
                    Kind::Store32Frame { .. } => (Family::Store32Frame, 4, 0xb900_0000),
                    Kind::Load8Frame { .. }
                    | Kind::Load16Frame { .. }
                    | Kind::Load32Frame { .. }
                    | Kind::Load64Frame { .. }
                    | Kind::LoadFloat64Frame { .. }
                    | Kind::StoreFloat64Frame { .. }
                    | Kind::FrameAddress { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if !disp.is_multiple_of(scale)
                    || disp / scale > 4095
                    || key != (MachineAlternativeKey { family, variant: 0 })
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let (Some(val), Some(scratch)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                if val == scratch {
                    return None;
                }
                let words = [opcode | ((disp / scale) << 10) | (31u32 << 5) | u32::from(val)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::FrameStore,
                    scale as u16,
                    &[ops[0].view],
                    &[ops[1].view],
                    val,
                    scratch,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- FrameAddress (alignment == 1, disp <= 4095) ---
            Kind::FrameAddress { slot, byte_offset } => {
                let addr = address?;
                if addr.symbolic.form() != post_allocation_machine::instructions::AddressForm::Frame
                    || addr.frame_alignment_bytes != 1
                    || key
                        != (MachineAlternativeKey {
                            family: Family::FrameAddress,
                            variant: 0,
                        })
                    || ops.len() != 1
                    || ops[0].operand != 0
                {
                    return None;
                }
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                if disp > 4095
                    || (matches!(
                        slot,
                        selected_instructions::FrameStorageSlotId::ActivationBase
                    ) && (byte_offset != 0 || disp != 0))
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let dst = self.aarch64.gpr64(ops[0].view)?;
                let words = [0x9100_0000 | (disp << 10) | (31u32 << 5) | u32::from(dst)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::FrameAddress,
                    0,
                    &[],
                    &[ops[0].view],
                    dst,
                    0,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- AddressOffset (disp <= 4095) ---
            Kind::AddressOffset { byte_offset } => {
                let addr = address?;
                if addr.symbolic.form()
                    != post_allocation_machine::instructions::AddressForm::Memory
                    || key
                        != (MachineAlternativeKey {
                            family: Family::AddressOffset,
                            variant: 0,
                        })
                    || ops.len() != 2
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                {
                    return None;
                }
                let Ok(disp) = u32::try_from(addr.displacement) else {
                    return None;
                };
                if byte_offset != disp
                    || disp > 4095
                    || encoding_admission::admit_address(selected.kind, Some(addr.symbolic))
                        .is_err()
                {
                    return None;
                }
                let (Some(base), Some(dst)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let words = [0x9100_0000 | (disp << 10) | (u32::from(base) << 5) | u32::from(dst)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Read0Write1,
                    0,
                    &[ops[0].view],
                    &[ops[1].view],
                    base,
                    dst,
                    0,
                    Some(addr),
                    Error::ArtifactMismatch
                );
            }

            // --- MaterializeBoolean* (`cset Xd, cond`) ---
            Kind::MaterializeBooleanEqual
            | Kind::MaterializeBooleanNotEqual
            | Kind::MaterializeBooleanU64LessThan
            | Kind::MaterializeBooleanI64LessThan
            | Kind::MaterializeBooleanU64LessOrEqual
            | Kind::MaterializeBooleanI64LessOrEqual => {
                if address.is_some() || ops.len() != 1 || ops[0].operand != 0 {
                    return None;
                }
                let (family, cond) = match selected.kind {
                    Kind::MaterializeBooleanEqual => (Family::MaterializeBooleanEqual, 0x0u8),
                    Kind::MaterializeBooleanNotEqual => (Family::MaterializeBooleanNotEqual, 0x1),
                    Kind::MaterializeBooleanU64LessThan => {
                        (Family::MaterializeBooleanU64LessThan, 0x3)
                    }
                    Kind::MaterializeBooleanI64LessThan => {
                        (Family::MaterializeBooleanI64LessThan, 0xb)
                    }
                    Kind::MaterializeBooleanU64LessOrEqual => {
                        (Family::MaterializeBooleanU64LessOrEqual, 0x9)
                    }
                    Kind::MaterializeBooleanI64LessOrEqual => {
                        (Family::MaterializeBooleanI64LessOrEqual, 0xd)
                    }
                    Kind::CompareI64Zero
                    | Kind::CompareI64
                    | Kind::CompareShiftedI64 { .. }
                    | Kind::CompareShiftedI32 { .. }
                    | Kind::TestShiftedI64 { .. }
                    | Kind::TestShiftedI32 { .. }
                    | Kind::CompareI64Immediate { .. }
                    | Kind::ConditionalCompareI64 { .. }
                    | Kind::ConditionalCompareI64Immediate { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::SelectTransformedI64 { .. }
                    | Kind::SelectI64 { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let dst = self.aarch64.gpr64(ops[0].view)?;
                let words = [0x9a9f_07e0 | ((u32::from(cond) ^ 1) << 12) | u32::from(dst)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Cset,
                    0,
                    &[],
                    &[ops[0].view],
                    dst,
                    0,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- SelectI64 / SelectTransformedI64 (`csel`/`csinc`/`csinv`/`csneg`) ---
            Kind::SelectI64 { .. } | Kind::SelectTransformedI64 { .. } => {
                if address.is_some()
                    || key
                        != (MachineAlternativeKey {
                            family: Family::SelectI64,
                            variant: 0,
                        })
                    || ops.len() != 3
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[2].operand != 2
                {
                    return None;
                }
                let (Some(r0), Some(r1), Some(r2)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                    self.aarch64.gpr64(ops[2].view),
                ) else {
                    return None;
                };
                let (cond, bits) = match selected.kind {
                    Kind::SelectI64 { condition } => (aarch64_select_cond(condition), 0u32),
                    Kind::SelectTransformedI64 {
                        condition,
                        transform,
                    } => {
                        let b = match transform {
                            selected_instructions::SelectArmTransform::Increment => 1u32 << 10,
                            selected_instructions::SelectArmTransform::Invert => 1u32 << 30,
                            selected_instructions::SelectArmTransform::Negate => {
                                (1u32 << 30) | (1u32 << 10)
                            }
                        };
                        (aarch64_select_cond(condition), b)
                    }
                    Kind::CompareI64Zero
                    | Kind::CompareI64
                    | Kind::CompareShiftedI64 { .. }
                    | Kind::CompareShiftedI32 { .. }
                    | Kind::TestShiftedI64 { .. }
                    | Kind::TestShiftedI32 { .. }
                    | Kind::CompareI64Immediate { .. }
                    | Kind::ConditionalCompareI64 { .. }
                    | Kind::ConditionalCompareI64Immediate { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::MaterializeBooleanEqual
                    | Kind::MaterializeBooleanNotEqual
                    | Kind::MaterializeBooleanU64LessThan
                    | Kind::MaterializeBooleanI64LessThan
                    | Kind::MaterializeBooleanU64LessOrEqual
                    | Kind::MaterializeBooleanI64LessOrEqual
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                let words = [0x9a80_0000
                    | (u32::from(r1) << 16)
                    | (u32::from(cond) << 12)
                    | (u32::from(r0) << 5)
                    | u32::from(r2)
                    | bits];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Csel,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[ops[2].view],
                    r0,
                    r1,
                    r2,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Additional 2-reg bit/logical/extend forms ---
            Kind::ExtendIntegerWord(_)
            | Kind::BitwiseNotI64
            | Kind::BitwiseAndI64Mask { .. }
            | Kind::ExtractBitsU64 { .. }
            | Kind::BitwiseAndI64Immediate { .. }
            | Kind::BitwiseOrI64Immediate { .. }
            | Kind::BitwiseXorI64Immediate { .. } => {
                if address.is_some() || ops.len() != 2 || ops[0].operand != 0 || ops[1].operand != 1
                {
                    return None;
                }
                let (Some(r0), Some(r1)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let (family, word) = match selected.kind {
                    Kind::ExtendIntegerWord(ext) => {
                        let base = if ext.is_signed() {
                            0x9340_0000u32
                        } else {
                            0xd340_0000
                        };
                        (
                            Family::ExtendIntegerWord,
                            base | (u32::from(ext.bits() - 1) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::BitwiseNotI64 => (
                        Family::BitwiseNotI64,
                        0xaa20_03e0 | (u32::from(r0) << 16) | u32::from(r1),
                    ),
                    Kind::BitwiseAndI64Mask { width } if (1..=63).contains(&width) => (
                        Family::BitwiseAndI64Mask,
                        0x9240_0000
                            | (u32::from(width - 1) << 10)
                            | (u32::from(r0) << 5)
                            | u32::from(r1),
                    ),
                    Kind::ExtractBitsU64 { shift, width }
                        if shift >= 1
                            && width >= 1
                            && u16::from(shift) + u16::from(width) <= 64 =>
                    {
                        (
                            Family::ExtractBitsU64,
                            0xd340_0000
                                | (u32::from(shift) << 16)
                                | (u32::from(shift + width - 1) << 10)
                                | (u32::from(r0) << 5)
                                | u32::from(r1),
                        )
                    }
                    Kind::BitwiseAndI64Immediate { mask }
                    | Kind::BitwiseOrI64Immediate { mask }
                    | Kind::BitwiseXorI64Immediate { mask } => {
                        let imm13 = selected_instructions::instructions::aarch64_logical_immediate_encoding(
                                mask,
                            )?;
                        let (fam, base) = match selected.kind {
                            Kind::BitwiseAndI64Immediate { .. } => {
                                (Family::BitwiseAndI64Immediate, 0x9200_0000u32)
                            }
                            Kind::BitwiseOrI64Immediate { .. } => {
                                (Family::BitwiseOrI64Immediate, 0xb200_0000)
                            }
                            Kind::BitwiseXorI64Immediate { .. } => {
                                (Family::BitwiseXorI64Immediate, 0xd200_0000)
                            }
                            Kind::MaterializeI64 { .. }
                            | Kind::CopyI64
                            | Kind::Bmi1AndnI64
                            | Kind::Bmi1BlsrI64
                            | Kind::Bmi2BzhiU64
                            | Kind::BitwiseAndI64
                            | Kind::BitwiseOrI64
                            | Kind::BitwiseXorI64
                            | Kind::BitwiseNotI64
                            | Kind::BitwiseAndI64Mask { .. }
                            | selected_instructions::selected_instruction_family!(packed_memory)
                            | selected_instructions::selected_instruction_family!(packed_float)
                            | selected_instructions::selected_instruction_family!(
                                packed_integer_arithmetic
                            )
                            | selected_instructions::selected_instruction_family!(packed_shifts)
                            | selected_instructions::selected_instruction_family!(
                                packed_width_changes
                            )
                            | selected_instructions::selected_instruction_family!(
                                packed_permutation
                            )
                            | selected_instructions::selected_instruction_family!(packed_bitwise)
                            | selected_instructions::selected_instruction_family!(
                                packed_register
                            )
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
                            | selected_instructions::selected_instruction_family!(division)
                            | selected_instructions::selected_instruction_family!(
                                integer_arithmetic
                            ) => return None,
                        };
                        (
                            fam,
                            base | (imm13 << 10) | (u32::from(r0) << 5) | u32::from(r1),
                        )
                    }
                    Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::Bmi1AndnI64
                    | Kind::Bmi1BlsrI64
                    | Kind::Bmi2BzhiU64
                    | Kind::BitwiseAndI64
                    | Kind::BitwiseOrI64
                    | Kind::BitwiseXorI64
                    | Kind::ZeroExtendU8
                    | Kind::ZeroExtendU32
                    | Kind::ZeroExtendU16
                    | Kind::SignExtendI8
                    | Kind::SignExtendI16
                    | Kind::SignExtendI32
                    | Kind::BitwiseAndI64Mask { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let words = [word];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Read0Write1,
                    0,
                    &[ops[0].view],
                    &[ops[1].view],
                    r0,
                    r1,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Shifted 3-reg ALU (`AddShiftedLeftI64`, `ShiftedAluI64/I32`) ---
            Kind::AddShiftedLeftI64 { .. }
            | Kind::ShiftedAluI64 { .. }
            | Kind::ShiftedAluI32 { .. } => {
                if address.is_some()
                    || ops.len() != 3
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[2].operand != 2
                {
                    return None;
                }
                let (family, opcode) = match selected.kind {
                    Kind::AddShiftedLeftI64 { shift } if (1..=63).contains(&shift) => (
                        Family::AddShiftedLeftI64,
                        0x8b00_0000 | (u32::from(shift) << 10),
                    ),
                    Kind::ShiftedAluI64 {
                        op,
                        shift_kind,
                        shift,
                    }
                    | Kind::ShiftedAluI32 {
                        op,
                        shift_kind,
                        shift,
                    } => {
                        let narrow = matches!(selected.kind, Kind::ShiftedAluI32 { .. });
                        if shift >= if narrow { 32 } else { 64 } {
                            return None;
                        }
                        let base = match op {
                            selected_instructions::ShiftedAluOp::Add => 0x8b00_0000u32,
                            selected_instructions::ShiftedAluOp::Subtract => 0xcb00_0000,
                            selected_instructions::ShiftedAluOp::BitwiseAnd => 0x8a00_0000,
                            selected_instructions::ShiftedAluOp::BitwiseOr => 0xaa00_0000,
                            selected_instructions::ShiftedAluOp::BitwiseXor => 0xca00_0000,
                        };
                        let op_bits = if narrow { base & 0x7fff_ffff } else { base }
                            | aarch64_shifted_register_bits(shift_kind, shift);
                        (
                            if narrow {
                                Family::ShiftedAluI32
                            } else {
                                Family::ShiftedAluI64
                            },
                            op_bits,
                        )
                    }
                    Kind::AddShiftedLeftI64 { .. }
                    | Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | Kind::WrappingShiftLeftI64
                    | Kind::WrappingShiftRightI64
                    | Kind::WrappingShiftRightU64
                    | Kind::Bmi2WrappingShiftI64 { .. }
                    | Kind::Bmi2ExactShiftI64 { .. }
                    | Kind::ExactShiftLeftI64 { .. }
                    | Kind::ExactShiftRightI64 { .. }
                    | Kind::ExactShiftRightU64 { .. }
                    | Kind::ShiftLeftI64Immediate { .. }
                    | Kind::ShiftRightU64Immediate { .. }
                    | Kind::ShiftRightI64Immediate { .. }
                    | Kind::RotateRightI64Immediate { .. }
                    | Kind::RotateRightI32Immediate { .. }
                    | Kind::ExtractBitsU64 { .. }
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let (Some(r0), Some(r1), Some(r2)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                    self.aarch64.gpr64(ops[2].view),
                ) else {
                    return None;
                };
                let words = [opcode | (u32::from(r1) << 16) | (u32::from(r0) << 5) | u32::from(r2)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Read01Write2,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[ops[2].view],
                    r0,
                    r1,
                    r2,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Shifted compares & tests ---
            Kind::CompareShiftedI64 { .. }
            | Kind::CompareShiftedI32 { .. }
            | Kind::TestShiftedI64 { .. }
            | Kind::TestShiftedI32 { .. } => {
                if address.is_some() || ops.len() != 2 || ops[0].operand != 0 || ops[1].operand != 1
                {
                    return None;
                }
                let (family, opcode) = match selected.kind {
                    Kind::CompareShiftedI64 { shift_kind, shift } if shift < 64 => (
                        Family::CompareShiftedI64,
                        0xeb00_001f | aarch64_shifted_register_bits(shift_kind, shift),
                    ),
                    Kind::CompareShiftedI32 { shift_kind, shift } if shift < 32 => (
                        Family::CompareShiftedI32,
                        0x6b00_001f | aarch64_shifted_register_bits(shift_kind, shift),
                    ),
                    Kind::TestShiftedI64 { shift_kind, shift } if shift < 64 => (
                        Family::TestShiftedI64,
                        0xea00_001f | aarch64_shifted_register_bits(shift_kind, shift),
                    ),
                    Kind::TestShiftedI32 { shift_kind, shift } if shift < 32 => (
                        Family::TestShiftedI32,
                        0x6a00_001f | aarch64_shifted_register_bits(shift_kind, shift),
                    ),
                    Kind::MaterializeI64 { .. }
                    | Kind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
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
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        return None;
                    }
                };
                if key != (MachineAlternativeKey { family, variant: 0 }) {
                    return None;
                }
                let (Some(r0), Some(r1)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                ) else {
                    return None;
                };
                let words = [opcode | (u32::from(r1) << 16) | (u32::from(r0) << 5)];
                finish_aarch64_words!(
                    words,
                    1,
                    Aarch64FastTemplate::Compare01,
                    0,
                    &[ops[0].view, ops[1].view],
                    &[],
                    r0,
                    r1,
                    0,
                    None,
                    Error::ImplicitFootprintMismatch(selected.id)
                );
            }

            // --- Load64Pair / Store64Pair ---
            Kind::Load64Pair { byte_offset } | Kind::Store64Pair { byte_offset } => {
                let is_load = matches!(selected.kind, Kind::Load64Pair { .. });
                let family = if is_load {
                    Family::Load64Pair
                } else {
                    Family::Store64Pair
                };
                if address.is_some()
                    || byte_offset % 8 != 0
                    || byte_offset > 504
                    || key != (MachineAlternativeKey { family, variant: 0 })
                    || ops.len() != 3
                    || ops[0].operand != 0
                    || ops[1].operand != 1
                    || ops[2].operand != 2
                {
                    return None;
                }
                let (Some(r0), Some(r1), Some(r2)) = (
                    self.aarch64.gpr64(ops[0].view),
                    self.aarch64.gpr64(ops[1].view),
                    self.aarch64.gpr64(ops[2].view),
                ) else {
                    return None;
                };
                if is_load && r1 == r2 {
                    return None;
                }
                let base = if is_load { 0xa940_0000u32 } else { 0xa900_0000 };
                let words = [base
                    | ((byte_offset / 8) << 15)
                    | (u32::from(r2) << 10)
                    | (u32::from(r0) << 5)
                    | u32::from(r1)];
                if is_load {
                    finish_aarch64_words!(
                        words,
                        1,
                        Aarch64FastTemplate::MemLoadPair,
                        0,
                        &[ops[0].view],
                        &[ops[1].view, ops[2].view],
                        r0,
                        r1,
                        r2,
                        None,
                        Error::ImplicitFootprintMismatch(selected.id)
                    );
                } else {
                    finish_aarch64_words!(
                        words,
                        1,
                        Aarch64FastTemplate::MemStorePair,
                        0,
                        &[ops[0].view, ops[1].view, ops[2].view],
                        &[],
                        r0,
                        r1,
                        r2,
                        None,
                        Error::ImplicitFootprintMismatch(selected.id)
                    );
                }
            }

            Kind::InvokeNoNormal { .. }
            | Kind::TailCall { .. }
            | Kind::RegisterAccess { .. }
            | Kind::InstalledInterruptCpuCheck { .. }
            | Kind::InstalledInterruptTaskCommit { .. }
            | Kind::InstalledInterruptTablePublication { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence
            | Kind::AtomicAccess { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::ScalarFloatBinaryReg { .. }
            | Kind::ScalarFloatUnaryReg { .. }
            | Kind::ScalarFloatCompareReg { .. }
            | Kind::CopyFloat64
            | Kind::ScalarFloatCompareFlags { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::Crash
            | Kind::PrivilegedCrash
            | Kind::PackedLoadI16x4ZeroExtend
            | Kind::PackedAesEncryptRound
            | Kind::PackedAesEncryptLastRound
            | Kind::PackedAesDecryptRound
            | Kind::PackedAesDecryptLastRound
            | Kind::PackedSha256Message1
            | Kind::PackedSha256Message2
            | Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedInsertHigh256Of512Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedAddF32x16
            | Kind::PackedMulF32x16
            | Kind::PackedUsdotAddU8I8x64ToI32x16
            | Kind::Vpternlogd128 { .. }
            | Kind::Vpternlogd256 { .. }
            | Kind::Vpternlogd512 { .. }
            | Kind::PackedFmaF32x16
            | Kind::PackedSha256Rounds2
            | Kind::PackedDeinterleave3U8x16
            | Kind::PackedInterleave3U8x16
            | Kind::PackedDeinterleave4U8x16
            | Kind::PackedInterleave4U8x16
            | Kind::PackedInterleave4U8x8
            | Kind::PackedCmpEqU8x16
            | Kind::PackedMovemaskU8x16
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedStore128Streaming { .. }
            | Kind::PackedUsdotAddU8I8x16ToI32x4
            | Kind::PackedLoad64ZeroExtend { .. }
            | Kind::PackedStore64 { .. }
            | Kind::PackedLoad32ZeroExtend { .. }
            | Kind::PackedStore32 { .. }
            | Kind::PackedLoad32ZeroExtendIndexed
            | Kind::PackedLoad32ScaledIndexed { .. }
            | Kind::PackedStore32Indexed
            | Kind::PackedLoad64ZeroExtendIndexed { .. }
            | Kind::PackedLoad128Indexed { .. }
            | Kind::PackedStore128Indexed { .. }
            | Kind::PackedLoad256Indexed { .. }
            | Kind::PackedStore256Indexed { .. }
            | Kind::PackedStore64Indexed { .. }
            | Kind::PackedLoad128Pair { .. }
            | Kind::PackedStore128Pair { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedFromGpr64ZeroExtend
            | Kind::PackedBroadcastGpr { .. }
            | Kind::PackedToGpr64
            | Kind::PackedHighToGpr64
            | Kind::PackedLaneToGpr { .. }
            | Kind::PackedMovemaskU8x16Reg
            | Kind::PackedMovemaskU8x32Reg
            | Kind::PackedMovemaskU32x4Reg
            | Kind::PackedMovemaskU64x2Reg
            | Kind::Float64ToVector128
            | Kind::Vector128ToFloat64
            | Kind::MaterializeScalarFloatImmediate { .. }
            | Kind::PackedFromGpr64Pair
            | Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
            | Kind::PackedShuffleI16x8Reg { .. }
            | Kind::PackedWidenU8x8ToI16x8Reg
            | Kind::PackedWidenHighU8x16ToI16x8Reg
            | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAddU32x4Reg
            | Kind::PackedUdotU8x16ToU32x4Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedClmulStepU64x2Reg
            | Kind::PackedClmulXorU64x2Reg
            | Kind::PackedAddF32x4Reg
            | Kind::PackedSubF32x4Reg
            | Kind::PackedMulF32x4Reg
            | Kind::PackedFmaF32x4Reg
            | Kind::PackedFmaF64x2Reg
            | Kind::PackedTableLookup2U8x16Reg
            | Kind::PackedAbsDiffI16x8Reg
            | Kind::PackedDifferenceReg { .. }
            | Kind::PackedBitSelectI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedTblU8x16Reg
            | Kind::PackedSanitizeTblIndicesU8x16Reg
            | Kind::PackedTblU8x16RawReg
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedMulI32x4Reg
            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenI16x4ToI32x4Reg
            | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
            | Kind::PackedNarrowI32x4ToI16x4WrappingReg
            | Kind::PackedSubI32x4Reg
            | Kind::PackedPackI32x4PairToI16x8SaturatingReg
            | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Kind::PackedWidenDupU8x4ToI16x8Reg
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenLowI16x8ToI32x4Reg
            | Kind::PackedWidenHighI16x8ToI32x4Reg
            | Kind::PackedCmpEqU8x16Reg
            | Kind::PackedCmpGtI8x16Reg
            | Kind::PackedBitAndU8x16Reg
            | Kind::PackedVexShiftLeftU32x4Reg { .. }
            | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedShiftLeftU32x4Reg { .. }
            | Kind::PackedShiftRightLogicalU32x4Reg { .. }
            | Kind::PackedShiftLeftI16x8Reg { .. }
            | Kind::PackedShiftRightLogicalI16x8Reg { .. }
            | Kind::PackedShiftLeftU64x2Reg { .. }
            | Kind::PackedShiftRightLogicalU64x2Reg { .. }
            | Kind::PackedShiftLeftBytesU8x16Reg { .. }
            | Kind::PackedShiftRightBytesU8x16Reg { .. }
            | Kind::PackedAlignRightBytesU8x16Reg { .. }
            | Kind::PackedShuffleU32x4Reg { .. }
            | Kind::PackedBitAndU32x4Reg
            | Kind::PackedBitAndNotU32x4Reg
            | Kind::PackedBitXorU32x4Reg
            | Kind::PackedBitOrU32x4Reg
            | Kind::PackedSubU8x16Reg
            | Kind::PackedMinU8x16Reg
            | Kind::PackedMaxU8x16Reg
            | Kind::PackedCmpEqU32x4Reg
            | Kind::PackedCmpGtI32x4Reg
            | Kind::PackedDivF32x4Reg
            | Kind::PackedAddF64x2Reg
            | Kind::PackedSubF64x2Reg
            | Kind::PackedMulF64x2Reg
            | Kind::PackedDivF64x2Reg
            | Kind::PackedMinF32x4Reg
            | Kind::PackedMaxF32x4Reg
            | Kind::PackedMinF64x2Reg
            | Kind::PackedMaxF64x2Reg
            | Kind::PackedNegF32x4Reg
            | Kind::PackedBitSelectF32x4Reg
            | Kind::PackedCmpEqF32x4Reg
            | Kind::PackedCmpLtF32x4Reg
            | Kind::PackedCmpLeF32x4Reg
            | Kind::PackedCmpEqF64x2Reg
            | Kind::PackedCmpLtF64x2Reg
            | Kind::PackedCmpLeF64x2Reg
            | Kind::PackedMulHighI16x8Reg
            | Kind::PackedMulHighRoundScaleI16x8Reg
            | Kind::PackedMulHighRoundScaleI16x8RawReg
            | Kind::PackedAddU64x2Reg
            | Kind::PackedSubU64x2Reg
            | Kind::PackedMaxI16x8Reg
            | Kind::PackedCmpEqI16x8Reg
            | Kind::PackedSaturatingAddU8x16Reg
            | Kind::PackedSaturatingSubU8x16Reg
            | Kind::PackedSaturatingAddI8x16Reg
            | Kind::PackedSaturatingSubI8x16Reg
            | Kind::PackedSaturatingAddI16x8Reg
            | Kind::PackedSaturatingSubI16x8Reg
            | Kind::PackedSaturatingAddU16x8Reg
            | Kind::PackedSaturatingSubU16x8Reg
            | Kind::PackedMinI8x16Reg
            | Kind::PackedMaxI8x16Reg
            | Kind::PackedMinU16x8Reg
            | Kind::PackedMaxU16x8Reg
            | Kind::PackedMinI32x4Reg
            | Kind::PackedMaxI32x4Reg
            | Kind::PackedMinU32x4Reg
            | Kind::PackedMaxU32x4Reg
            | Kind::PackedAvgU8x16Reg
            | Kind::PackedAvgU16x8Reg
            | Kind::PackedMulHighU16x8Reg
            | Kind::PackedMulAddWordsToI32x4Reg
            | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
            | Kind::PackedCmpEqU64x2Reg
            | Kind::PackedCmpGtI64x2Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAbsI8x16Reg
            | Kind::PackedAbsI32x4Reg
            | Kind::PackedSqrtF32x4Reg
            | Kind::PackedSqrtF64x2Reg
            | Kind::PackedConvertI32x4ToF32x4Reg
            | Kind::PackedConvertF16x4ToF32x4Reg
            | Kind::PackedConvertF32x4ToF16x4Reg
            | Kind::PackedConvertF32x4ToI32x4SaturatingReg
            | Kind::PackedMulAddI32x4Reg
            | Kind::PackedMulSubI32x4Reg
            | Kind::PackedMulAddI16x8Reg
            | Kind::PackedMulSubI16x8Reg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCopy128Reg
            | Kind::VZeroUpper
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStoreInteger512 { .. }
            | Kind::PackedLoad512 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedStore256 { .. }
            | Kind::PackedMaterializeZero256
            | Kind::PackedMaterializeZero512
            | Kind::PackedBroadcastGpr256 { .. }
            | Kind::PackedBroadcastLoad64To256 { .. }
            | Kind::PackedBroadcastLoad128To256 { .. }
            | Kind::PackedCopy512Reg
            | Kind::PackedCopy256Reg
            | Kind::PackedSplatF32x8Reg
            | Kind::PackedAddF32x8Reg
            | Kind::PackedSubF32x8Reg
            | Kind::PackedMulF32x8Reg
            | Kind::PackedFmaF32x8Reg
            | Kind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Kind::PackedUsdotAddU8I8x32ToI32x8Reg
            | Kind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | Kind::PackedConvertF16x8ToF32x8Reg
            | Kind::PackedConvertF32x8ToF16x8Reg
            | Kind::PackedHsumF32x8ToF32Reg
            | Kind::PackedAddI16x16Reg
            | Kind::PackedSubI16x16Reg
            | Kind::PackedMaddI16x16ToI32x8Reg
            | Kind::PackedAddI32x8Reg
            | Kind::PackedSubI32x8Reg
            | Kind::PackedMulI32x8Reg
            | Kind::PackedPackI32x8ToI16x16Reg
            | Kind::PackedNarrowI16x16ToU8x32Reg
            | Kind::PackedSraI16x16Reg { .. }
            | Kind::PackedSraI32x8Reg { .. }
            | Kind::PackedSllI32x8Reg { .. }
            | Kind::PackedMinI32x8Reg
            | Kind::PackedMaxI32x8Reg
            | Kind::PackedSrlI32x8Reg { .. }
            | Kind::PackedPermuteVarI32x8Reg
            | Kind::PackedMinI16x16Reg
            | Kind::PackedMaxI16x16Reg
            | Kind::PackedSllI16x16Reg { .. }
            | Kind::PackedSrlI16x16Reg { .. }
            | Kind::PackedMinF32x8Reg
            | Kind::PackedMaxF32x8Reg
            | Kind::PackedConvertF32x8ToI32x8SaturatingReg
            | Kind::PackedConvertI32x8ToF32x8Reg
            | Kind::PackedCmpGtI16x16Reg
            | Kind::PackedCmpF32x8Reg { .. }
            | Kind::PackedAndNotU8x32Reg
            | Kind::PackedAbsDiffI16x16Reg
            | Kind::PackedWidenU8x16ToI16x16Reg
            | Kind::PackedWidenI16x8ToI32x8Reg
            | Kind::PackedAddU8x32Reg
            | Kind::PackedSubU8x32Reg
            | Kind::PackedSaturatingAddU8x32Reg
            | Kind::PackedSaturatingSubU8x32Reg
            | Kind::PackedSaturatingAddI16x16Reg
            | Kind::PackedSaturatingSubI16x16Reg
            | Kind::PackedXorU8x32Reg
            | Kind::PackedAndU8x32Reg
            | Kind::PackedOrU8x32Reg
            | Kind::PackedSaturatingAddI8x32Reg
            | Kind::PackedSaturatingAddU16x16Reg
            | Kind::PackedSaturatingSubU16x16Reg
            | Kind::PackedCmpEqI16x16Reg
            | Kind::PackedAddI64x4Reg
            | Kind::PackedSubI64x4Reg
            | Kind::PackedCmpEqI64x4Reg
            | Kind::PackedCmpGtI64x4Reg
            | Kind::PackedSaturatingSubI8x32Reg
            | Kind::PackedMinI8x32Reg
            | Kind::PackedMaxI8x32Reg
            | Kind::PackedCmpGtI8x32Reg
            | Kind::PackedMinU8x32Reg
            | Kind::PackedShuffleBytesU8x32Reg
            | Kind::PackedMaxU8x32Reg
            | Kind::PackedEqualU8x32Reg
            | Kind::PackedUnpackLowWordsI16x16Reg
            | Kind::PackedUnpackHighWordsI16x16Reg
            | Kind::PackedPackInLanesI32x8ToI16x16Reg
            | Kind::PackedUnpackLowDoublewordsI16x16Reg
            | Kind::PackedUnpackHighDoublewordsI16x16Reg
            | Kind::PackedUnpackLowQuadwordsI16x16Reg
            | Kind::PackedUnpackHighQuadwordsI16x16Reg
            | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Kind::PackedBlendHalvesI256Reg
            | Kind::PackedInsertHigh128Of256Reg
            | Kind::PackedExtractLow128Of256Reg
            | Kind::PackedExtractHigh128Of256Reg
            | Kind::PackedWidenLowInLanesU8x32Reg
            | Kind::PackedWidenHighInLanesU8x32Reg
            | Kind::PackedMulI16x16Reg
            | Kind::PackedMulHighI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16RawReg
            | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
            | Kind::PackedAlignRightBytesU8x32Reg { .. }
            | Kind::PackedPermute2x128I16x16Reg { .. }
            | Kind::PackedWidenU8x8ToI32x8Reg
            | Kind::PackedUnpackLowBytesU8x32Reg
            | Kind::PackedUnpackHighBytesU8x32Reg
            | Kind::PackedUnpackLowBytesU8x16Reg
            | Kind::PackedUnpackHighBytesU8x16Reg
            | Kind::PackedConcatU8x8Reg
            | Kind::PackedWidenAddU8x8ToI16x8Reg
            | Kind::PackedWidenAddHighU8x16ToI16x8Reg
            | Kind::PackedWidenMulU8x8ToU16x8Reg
            | Kind::PackedWidenMulHighU8x16ToU16x8Reg
            | Kind::PackedWidenMulAddU8x8ToU16x8Reg
            | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Kind::PackedWidenMulI16x4ToI32x4Reg
            | Kind::PackedWidenMulHighI16x8ToI32x4Reg
            | Kind::PackedWidenMulAddI16x4ToI32x4Reg
            | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Kind::PackedWidenMulI32x2ToI64x2Reg
            | Kind::PackedWidenMulHighI32x4ToI64x2Reg
            | Kind::PackedWidenMulU32x2ToU64x2Reg
            | Kind::PackedWidenMulHighU32x4ToU64x2Reg
            | Kind::PackedWidenMulAddI32x2ToI64x2Reg
            | Kind::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Kind::PackedWidenMulAddU32x2ToU64x2Reg
            | Kind::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Kind::PackedUdotAddU8x16ToU32x4Reg
            | Kind::PackedSdotAddI8x16ToI32x4Reg
            | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
            | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedCmpGeU16x8Reg
            | Kind::PackedCmpGtU16x8Reg
            | Kind::PackedSubHalvingU16x8Reg
            | Kind::PackedShiftLanesI16x8Reg
            | Kind::PackedShiftLanesU16x8Reg
            | Kind::PackedShiftLeftUniformI16x8Reg
            | Kind::PackedVexShiftLeftUniformI16x8Reg
            | Kind::PackedSseBinary128Reg { .. }
            | Kind::PackedSseUnary128Reg { .. }
            | Kind::PackedSseMaterializeZero
            | Kind::PackedSadU8x32Reg
            | Kind::PackedAbsI8x32Reg
            | Kind::PackedAbsI16x16Reg
            | Kind::PackedAbsI32x8Reg
            | Kind::PackedMinU16x16Reg
            | Kind::PackedMaxU16x16Reg
            | Kind::PackedMinU32x8Reg
            | Kind::PackedMaxU32x8Reg
            | Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Kind::PackedAbsF32x4Reg
            | Kind::PackedAbsF64x2Reg
            | Kind::PackedNegF64x2Reg
            | Kind::PackedReduceIntReg { .. }
            | Kind::PackedReduceFloatReg { .. }
            | Kind::PackedShuffleGeneralI16x8Reg { .. }
            | Kind::PackedDeinterleave3U8x16MemToRegs
            | Kind::PackedInterleave3U8x16RegsToMem
            | Kind::PackedDeinterleave4U8x16MemToRegs
            | Kind::PackedInterleave4U8x16RegsToMem
            | Kind::PackedInterleave4U8x8RegsToMem
            | Kind::LoadPacked { .. }
            | Kind::StorePacked { .. }
            | Kind::HostedExitProcessI32
            | Kind::HostedWriteByteI32 { .. }
            | Kind::MultiplyAddI64
            | Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed
            | Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }
            | Kind::CompareMemI64 { .. }
            | Kind::CompareMemI64Immediate { .. }
            | Kind::AddMemI64 { .. }
            | Kind::PackedLoad256Frame { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedLoad128Frame { .. }
            | Kind::PackedStore256Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedStore128Frame { .. }
            | Kind::PackedLoad128FramePair { .. }
            | Kind::PackedStore128FramePair { .. }
            | Kind::LoadFloat64Frame { .. }
            | Kind::StoreFloat64Frame { .. }
            | Kind::ImageAddress { .. }
            | Kind::CallUnit { .. }
            | Kind::ConditionalCompareI64 { .. }
            | Kind::ConditionalCompareI64Immediate { .. }
            | Kind::MultiplyHighU64
            | Kind::MultiplyHighI64
            | Kind::SaturatingAdd { .. }
            | Kind::SaturatingSubtract { .. }
            | Kind::SaturatingMultiply { .. }
            | Kind::TrappingInteger { .. }
            | Kind::Bmi1AndnI64
            | Kind::Bmi1BlsrI64
            | Kind::Bmi2BzhiU64
            | Kind::WrappingShiftLeftI64
            | Kind::WrappingShiftRightI64
            | Kind::WrappingShiftRightU64
            | Kind::Bmi2WrappingShiftI64 { .. }
            | Kind::Bmi2ExactShiftI64 { .. }
            | Kind::ExactShiftLeftI64 { .. }
            | Kind::ExactShiftRightI64 { .. }
            | Kind::ExactShiftRightU64 { .. }
            | Kind::Float32ToBits
            | Kind::Float64ToBits
            | Kind::BitsToFloat32
            | Kind::BitsToFloat64
            | Kind::ExactMultiplyI64Immediate { .. }
            | Kind::WrappingMultiplyI64Immediate { .. }
            | Kind::RotateRightI64Immediate { .. }
            | Kind::RotateRightI32Immediate { .. }
            | Kind::ReturnAggregate { .. }
            | Kind::CallScalar { .. }
            | Kind::NormalizedForeignCall { .. }
            | Kind::CallAggregate { .. }
            | Kind::SaveFloatingControl { .. }
            | Kind::RestoreFloatingControl { .. }
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(division) => {}
        }
        None
    }

    fn encode_function(
        &mut self,
        target: NativeTarget,
        use_x86_64_simd_batch: bool,
        use_aarch64_fast_batch: bool,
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
                if use_aarch64_fast_batch
                    && let Some(result) = self.try_encode_aarch64_row(
                        target,
                        operation,
                        &machine_instruction,
                        physical,
                        address,
                    )
                {
                    result?;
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
        use_aarch64_fast_batch: bool,
        function: &SelectedFunction,
        machine_function: &PostAllocationMachineFunction,
        geometry: Option<&machine_code::FunctionTargetFrameLayout>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<SelectedFormEncodingCounts, Error> {
        self.rows.clear();
        self.counts = SelectedFormEncodingCounts::default();
        self.encoded.clear_bytes_and_addresses();
        self.encode_function(
            target,
            use_x86_64_simd_batch,
            use_aarch64_fast_batch,
            function,
            machine_function,
            geometry,
            physical,
        )?;
        if use_x86_64_simd_batch {
            self.flush_all()?;
        }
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
        let mut rows = self.rows.clone();
        let store = self.encoded.snapshot_function(&mut rows);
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
    let use_aarch64_fast_batch = target.architecture == Architecture::Aarch64
        && physical.identity()
            == isa_aarch64::validated_aarch64_physical_register_model().identity();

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
                    use_aarch64_fast_batch,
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
