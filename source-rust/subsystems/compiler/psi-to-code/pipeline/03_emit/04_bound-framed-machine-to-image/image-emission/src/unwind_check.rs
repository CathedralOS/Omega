// Support module for `image-emission`: independently reads back emitted PE
// `.pdata`/`.xdata` unwind records and compares them with Stage 09's frame plan.

//! Check a Windows image's unwind records against the frame layout plan.
//!
//! The writer builds `.pdata`/`.xdata` from the prologue steps that frame
//! encoding recorded. This check reads the finished bytes back with
//! `image_pe::read_pe_function_frames` and compares them with stage 09's frame layout
//! instead: every compiled function whose frame releases bytes or restores a
//! register must have exactly one record over its whole span, and undoing that
//! record must release the planned extent and reload each planned register
//! from its planned slot. A record for any other range is refused.

use crate::ObjectArtifact;
use calling_conventions::MachineRegister;
use diagnostics::Diagnostic;
use image::EmittedImageOutput;
use image_pe::{PeFunctionFrame, read_pe_function_frames};

pub(crate) fn validate(
    artifact: &ObjectArtifact,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let failure = |detail: String| {
        Diagnostic::error(format!("PE unwind records: {detail}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
    };
    let image_base =
        image_base(&output.bytes).ok_or_else(|| failure("image has no PE32+ image base".into()))?;
    let text_rva = output
        .final_image_layout
        .text_address
        .checked_sub(image_base)
        .and_then(|rva| u32::try_from(rva).ok())
        .ok_or_else(|| failure("text lies below the image base".into()))?;
    let mut expected = Vec::new();
    planned_frames(artifact, 0, text_rva, &mut expected).map_err(failure)?;
    for private in artifact.private_functions() {
        planned_frames(&private.body, private.text_offset, text_rva, &mut expected)
            .map_err(failure)?;
    }
    if !expected.is_sorted_by_key(|frame| frame.begin_rva) {
        expected.sort_unstable_by_key(|frame| frame.begin_rva);
    }
    let mut found = read_pe_function_frames(&output.bytes).map_err(failure)?;
    // Stage 09's unwind plan models frame extent and saved-register slots, not
    // individual epilogue offsets, so we clear `epilogue_offsets` before comparing.
    for frame in &mut found {
        frame.epilogue_offsets.clear();
    }
    if found != expected {
        let missing = expected.iter().find(|frame| !found.contains(frame));
        let extra = found.iter().find(|frame| !expected.contains(frame));
        return Err(failure(format!(
            "records differ from the frame plan; planned but not recorded: {missing:?}; recorded but not planned: {extra:?}"
        )));
    }
    Ok(())
}

fn image_base(bytes: &[u8]) -> Option<u64> {
    // ImageBase sits 24 bytes into the PE32+ optional header, which follows
    // the 4-byte signature and the 20-byte COFF header.
    let pe = crate::codec_bytes::u32_at(bytes, 0x3c)? as usize;
    let base_offset = pe.checked_add(24 + 24)?;
    crate::codec_bytes::u64_at(bytes, base_offset)
}

/// The frames stage 09 planned for one body, placed at `body_offset` in `.text`.
fn planned_frames(
    body: &ObjectArtifact,
    body_offset: usize,
    text_rva: u32,
    frames: &mut Vec<PeFunctionFrame>,
) -> Result<(), String> {
    let readback = body.emission_input.readback();
    let physical = readback.physical();
    frames.reserve(readback.frame.functions.len());
    for layout in &readback.frame.functions {
        if layout.unwind.released_bytes == 0 && layout.unwind.restores.is_empty() {
            continue;
        }
        let function = body.function_on_machine(layout.machine).ok_or_else(|| {
            format!(
                "framed machine {} has no placed function",
                layout.machine.get()
            )
        })?;
        let offset = body_offset
            .checked_add(function.location.text_offset)
            .ok_or("function offset overflows")?;
        let begin_rva = u32::try_from(offset)
            .ok()
            .and_then(|offset| text_rva.checked_add(offset))
            .ok_or("function lies beyond a 32-bit RVA")?;
        let end_rva = u32::try_from(function.location.byte_count)
            .ok()
            .and_then(|size| begin_rva.checked_add(size))
            .ok_or("function lies beyond a 32-bit RVA")?;
        let mut saved = Vec::with_capacity(layout.unwind.restores.len());
        for restore in &layout.unwind.restores {
            // `rsp` is restored implicitly by `released_bytes`, never via a saved-register slot.
            let register = target_x86_64::x86_64_machine_register(physical, restore.view)
                .or_else(|| target_aarch64::aarch64_machine_register(physical, restore.view))
                .filter(|register| *register != MachineRegister::X86Rsp)
                .ok_or_else(|| {
                    format!("frame plan restores unsupported view {:?}", restore.view)
                })?;
            saved.push((register, restore.frame_offset_bytes));
        }
        if !saved.is_sorted() {
            saved.sort_unstable();
        }
        frames.push(PeFunctionFrame {
            begin_rva,
            end_rva,
            frame_bytes: layout.unwind.released_bytes,
            saved,
            epilogue_offsets: Vec::new(),
        });
    }
    Ok(())
}
