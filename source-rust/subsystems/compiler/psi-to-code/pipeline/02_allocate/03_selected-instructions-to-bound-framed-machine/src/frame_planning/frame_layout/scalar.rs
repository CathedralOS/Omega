//! Word-sized frames for the Alpha register convention.
use super::storage::{FrameArea, place_storage};
use super::{FramePreservationPlacement, MAX_FRAME_BYTES, TargetFrameLayoutError, align_up_frame};
use calling_conventions::ALPHA_CALLEE_SAVED_REGISTERS;

const WORD_BYTES: u64 = 8;

/// Byte offsets start at the frame bottom. After the stack grows, its bottom
/// is the new stack pointer minus `size_bytes`. Alpha maintains its return
/// addresses separately, so there is no return-address slot in this frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScalarFrame {
    pub size_bytes: u64,
    pub local_offsets: Vec<u64>,
    pub spill_offsets: Vec<u64>,
    pub saved_registers: Vec<(u8, u64)>,
}

/// `spills` counts distinct slots after allocation. Several live ranges can
/// also use one preserved register, which needs just one save and restore.
pub fn plan_scalar_frame(
    locals: usize,
    spills: usize,
    saved: &[u8],
) -> Result<ScalarFrame, String> {
    if let Some(register) = saved
        .iter()
        .copied()
        .find(|r| !ALPHA_CALLEE_SAVED_REGISTERS.contains(r))
    {
        return Err(format!("R{register} is not an Alpha callee-saved register"));
    }
    layout(locals, spills, saved).map_err(|error| format!("invalid Alpha frame: {error:?}"))
}

fn layout(
    locals: usize,
    spills: usize,
    saved: &[u8],
) -> Result<ScalarFrame, TargetFrameLayoutError> {
    let mut saves = FrameArea::empty();
    let mut saved_registers = Vec::new();
    for register in ALPHA_CALLEE_SAVED_REGISTERS.filter(|r| saved.contains(r)) {
        saved_registers.push((register, saves.reserve(WORD_BYTES, WORD_BYTES)?));
    }

    // Validate the complete extent before allocating either offset vector.
    let words = |count: usize| {
        u64::try_from(count)
            .ok()
            .and_then(|n| n.checked_mul(WORD_BYTES))
            .ok_or(TargetFrameLayoutError::GeometryOverflow)
    };
    let (storage, (local_base, spill_base)) = place_storage(
        0,
        FramePreservationPlacement::AboveLocals,
        saves,
        None,
        |area| {
            let local_base = area.reserve(words(locals)?, WORD_BYTES)?;
            let spill_base = area.reserve(words(spills)?, WORD_BYTES)?;
            Ok((local_base, spill_base))
        },
    )?;
    let convention = register_environment::validated_alpha_physical_register_model()
        .model()
        .convention_named("alpha")
        .ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    let size_bytes = align_up_frame(storage.used_bytes, u64::from(convention.stack_alignment))?;
    if size_bytes > MAX_FRAME_BYTES {
        return Err(TargetFrameLayoutError::GeometryOverflow);
    }
    for (_, offset) in &mut saved_registers {
        *offset += storage.preservation_offset;
    }
    let offsets = |base: u64, count: usize| {
        (0..count)
            .map(|index| base + index as u64 * WORD_BYTES)
            .collect()
    };
    Ok(ScalarFrame {
        size_bytes,
        local_offsets: offsets(local_base, locals),
        spill_offsets: offsets(spill_base, spills),
        saved_registers,
    })
}
