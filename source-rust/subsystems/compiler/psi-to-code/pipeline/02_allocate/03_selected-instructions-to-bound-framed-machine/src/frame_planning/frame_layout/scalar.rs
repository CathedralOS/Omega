// Shared word-sized scalar and RISC-V LP64D stack-frame planners built on `storage::place_storage`.

use super::storage::{FrameArea, place_storage};
use super::{FramePreservationPlacement, MAX_FRAME_BYTES, TargetFrameLayoutError, align_up_frame};
use calling_conventions::{
    ALPHA_CALLEE_SAVED_REGISTERS, RISCV_CALLEE_SAVED_REGISTERS, RISCV_FLOAT_CALLEE_SAVED_REGISTERS,
};

const WORD_BYTES: u64 = 8;
const ALPHA_CALLEE_SAVED_MASK: u32 = 0xFF << 24;
const RISCV_CALLEE_SAVED_MASK: u32 = (1 << 8) | (1 << 9) | (0x3FF << 18);

const fn build_saved_register_mask(saved: &[u8], allowed_mask: u32) -> Result<u32, u8> {
    let mut mask = 0u32;
    let mut index = 0;
    while index < saved.len() {
        let register = saved[index];
        if register >= 32 {
            return Err(register);
        }
        let bit = 1u32 << register;
        if (allowed_mask & bit) == 0 {
            return Err(register);
        }
        mask |= bit;
        index += 1;
    }
    Ok(mask)
}

/// A dense run of word slots. Frame planning checks the entire byte
/// extent before constructing the run, so even the last slot fits.
#[derive(Clone, Debug, PartialEq, Eq)]
struct WordSlots {
    base: u64,
    count: usize,
}

impl WordSlots {
    fn offset(&self, index: usize) -> Option<u64> {
        (index < self.count).then(|| self.base + index as u64 * WORD_BYTES)
    }
}

/// Byte offsets start at the frame bottom. This is the new sp on RISC-V
/// and the new stack pointer minus `size_bytes` on upward-growing Alpha.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScalarFrame {
    pub size_bytes: u64,
    locals: WordSlots,
    spills: WordSlots,
    pub saved_registers: Vec<(u8, u64)>, // Ends with (fp, ra) on RISC-V.
}

impl ScalarFrame {
    // AlphaBootstrapV5 starts the upward-growing data stack immediately
    // above the descending return stack. Reserve the upper half
    // of memory for the heap, as in Omega's Alpha tape writer.
    pub const ALPHA_STACK_ORIGIN: u64 = 0x1000_0000;
    const ALPHA_FRAME_LIMIT: u64 = (1u64 << 36) - Self::ALPHA_STACK_ORIGIN;

    pub fn local_offset(&self, index: usize) -> Option<u64> {
        self.locals.offset(index)
    }

    pub fn spill_offset(&self, index: usize) -> Option<u64> {
        self.spills.offset(index)
    }
}

/// `spills` counts distinct slots after allocation. Several live ranges can
/// also use one preserved register, which needs just one save and restore.
pub fn plan_scalar_frame(
    locals: usize,
    spills: usize,
    saved: &[u8],
) -> Result<ScalarFrame, String> {
    let saved_mask = build_saved_register_mask(saved, ALPHA_CALLEE_SAVED_MASK)
        .map_err(|register| format!("R{register} is not an Alpha callee-saved register"))?;
    let convention = register_environment::validated_alpha_physical_register_model()
        .model()
        .convention_named("alpha")
        .ok_or("missing Alpha calling convention")?;
    layout(
        locals,
        spills,
        ALPHA_CALLEE_SAVED_REGISTERS.filter(|register| (saved_mask & (1u32 << *register)) != 0),
        saved_mask.count_ones() as usize,
        convention.stack_alignment,
        ScalarFrame::ALPHA_FRAME_LIMIT,
        None,
    )
    .map_err(|error| format!("invalid Alpha frame: {error:?}"))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Riscv64Frame {
    pub size_bytes: u64, // 16-byte-aligned total frame size; bounded by `MAX_FRAME_BYTES`.
    pub local_offsets: Vec<u64>, // Byte offsets from new `sp` for each variable-sized aligned local.
    pub spill_offsets: Vec<u64>, // Byte offsets from new `sp` for each 8-byte spill slot.
    pub saved_int_registers: Vec<(u8, u64)>, // Saved `s1..s11` plus the trailing `(x8/fp, x1/ra)` frame record.
    pub saved_float_registers: Vec<(u8, u64)>, // Saved `fs0..fs11` immediately above integer saves.
}

/// Plan an LP64D frame with variable-sized aligned locals, word-sized spill
/// slots, and callee-saved integer (`s1..s11`) and floating-point (`fs0..fs11`)
/// registers. The frame record (`fp`, `ra`) sits immediately below caller `sp`.
pub fn plan_riscv64_frame_extended(
    local_layouts: &[(u64, u64)],
    spills: usize,
    saved_int: &[u8],
    saved_float: &[u8],
) -> Result<Riscv64Frame, String> {
    // Strip `x8` (`s0`/`fp`) from the general save set because we always place
    // it in the fixed two-word `(fp, ra)` frame record at the top of the frame.
    let int_mask = build_saved_register_mask(saved_int, RISCV_CALLEE_SAVED_MASK)
        .map_err(|register| format!("x{register} is not an LP64D callee-saved register"))?
        & !(1u32 << 8);
    let float_mask = build_saved_register_mask(saved_float, RISCV_CALLEE_SAVED_MASK)
        .map_err(|register| format!("f{register} is not an LP64D callee-saved float register"))?;
    let convention = register_environment::validated_riscv64_physical_register_model()
        .model()
        .convention_named("lp64d")
        .ok_or("missing LP64D calling convention")?;
    let int_registers = RISCV_CALLEE_SAVED_REGISTERS
        .into_iter()
        .filter(|register| (int_mask & (1u32 << *register)) != 0);
    let float_registers = RISCV_FLOAT_CALLEE_SAVED_REGISTERS
        .into_iter()
        .filter(|register| (float_mask & (1u32 << *register)) != 0);
    layout_riscv64(
        local_layouts,
        spills,
        int_registers,
        int_mask.count_ones() as usize,
        float_registers,
        float_mask.count_ones() as usize,
        convention.stack_alignment,
    )
    .map_err(|error| format!("invalid LP64D frame: {error:?}"))
}

fn layout_riscv64(
    local_layouts: &[(u64, u64)],
    spills: usize,
    saved_int: impl Iterator<Item = u8>,
    saved_int_count: usize,
    saved_float: impl Iterator<Item = u8>,
    saved_float_count: usize,
    stack_alignment: u16,
) -> Result<Riscv64Frame, TargetFrameLayoutError> {
    let mut saves = FrameArea::empty();
    let mut saved_int_registers = Vec::with_capacity(saved_int_count + 2);
    for register in saved_int {
        saved_int_registers.push((register, saves.reserve(WORD_BYTES, WORD_BYTES)?));
    }
    let mut saved_float_registers = Vec::with_capacity(saved_float_count);
    for register in saved_float {
        saved_float_registers.push((register, saves.reserve(WORD_BYTES, WORD_BYTES)?));
    }
    let spill_bytes = u64::try_from(spills)
        .ok()
        .and_then(|count| count.checked_mul(WORD_BYTES))
        .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
    let (storage, (local_offsets, spill_base)) = place_storage(
        0,
        FramePreservationPlacement::AboveLocals,
        saves,
        Some(2 * WORD_BYTES),
        |area| {
            let mut local_offsets = Vec::with_capacity(local_layouts.len());
            for &(byte_size, alignment) in local_layouts {
                let align = alignment.max(1);
                let offset = area.reserve(byte_size, align)?;
                local_offsets.push(offset);
            }
            let spill_base = area.reserve(spill_bytes, WORD_BYTES)?;
            Ok((local_offsets, spill_base))
        },
    )?;
    let size_bytes = align_up_frame(storage.used_bytes, u64::from(stack_alignment))?;
    if size_bytes > MAX_FRAME_BYTES {
        return Err(TargetFrameLayoutError::GeometryOverflow);
    }
    for (_, offset) in &mut saved_int_registers {
        *offset += storage.preservation_offset;
    }
    for (_, offset) in &mut saved_float_registers {
        *offset += storage.preservation_offset;
    }
    let link_offset = storage
        .link_offset
        .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
    saved_int_registers.push((8, link_offset));
    saved_int_registers.push((1, link_offset + WORD_BYTES));
    let spill_offsets = (0..spills)
        .map(|index| spill_base + index as u64 * WORD_BYTES)
        .collect();
    Ok(Riscv64Frame {
        size_bytes,
        local_offsets,
        spill_offsets,
        saved_int_registers,
        saved_float_registers,
    })
}

/// The frame pointer points to the caller's sp. Put the two-word frame record
/// immediately below it, after any alignment padding, so fp-8 holds ra and
/// fp-16 holds the previous fp even with an odd number of spills or saves.
pub fn plan_riscv64_frame(
    locals: usize,
    spills: usize,
    saved: &[u8],
) -> Result<ScalarFrame, String> {
    // Strip `x8` (`s0`/`fp`) so it is saved once in the `(fp, ra)` frame record.
    let saved_mask = build_saved_register_mask(saved, RISCV_CALLEE_SAVED_MASK)
        .map_err(|register| format!("x{register} is not an LP64D callee-saved register"))?
        & !(1u32 << 8);
    let convention = register_environment::validated_riscv64_physical_register_model()
        .model()
        .convention_named("lp64d")
        .ok_or("missing LP64D calling convention")?;
    let registers = RISCV_CALLEE_SAVED_REGISTERS
        .into_iter()
        .filter(|register| (saved_mask & (1u32 << *register)) != 0);
    layout(
        locals,
        spills,
        registers,
        saved_mask.count_ones() as usize,
        convention.stack_alignment,
        MAX_FRAME_BYTES,
        Some([8, 1]),
    )
    .map_err(|error| format!("invalid LP64D frame: {error:?}"))
}

fn layout(
    locals: usize,
    spills: usize,
    saved: impl Iterator<Item = u8>,
    saved_count: usize,
    stack_alignment: u16,
    limit: u64,
    frame_record: Option<[u8; 2]>,
) -> Result<ScalarFrame, TargetFrameLayoutError> {
    let mut saves = FrameArea::empty();
    let mut saved_registers =
        Vec::with_capacity(saved_count + usize::from(frame_record.is_some()) * 2);
    for register in saved {
        saved_registers.push((register, saves.reserve(WORD_BYTES, WORD_BYTES)?));
    }

    let words = |count: usize| {
        u64::try_from(count)
            .ok()
            .and_then(|word_count| word_count.checked_mul(WORD_BYTES))
            .ok_or(TargetFrameLayoutError::GeometryOverflow)
    };
    let (storage, (local_base, spill_base)) = place_storage(
        0,
        FramePreservationPlacement::AboveLocals,
        saves,
        frame_record.map(|_| 2 * WORD_BYTES),
        |area| {
            let local_base = area.reserve(words(locals)?, WORD_BYTES)?;
            let spill_base = area.reserve(words(spills)?, WORD_BYTES)?;
            Ok((local_base, spill_base))
        },
    )?;
    let size_bytes = align_up_frame(storage.used_bytes, u64::from(stack_alignment))?;
    if size_bytes > limit {
        return Err(TargetFrameLayoutError::GeometryOverflow);
    }
    for (_, offset) in &mut saved_registers {
        *offset += storage.preservation_offset;
    }
    if let Some([previous_frame, return_address]) = frame_record {
        let offset = storage
            .link_offset
            .ok_or(TargetFrameLayoutError::NonCanonicalLayout)?;
        saved_registers.push((previous_frame, offset));
        saved_registers.push((return_address, offset + WORD_BYTES));
    }
    Ok(ScalarFrame {
        size_bytes,
        locals: WordSlots {
            base: local_base,
            count: locals,
        },
        spills: WordSlots {
            base: spill_base,
            count: spills,
        },
        saved_registers,
    })
}
