// We encode the AAPCS64 fixed-frame prologue/epilogue protocol, page-granule
// stack-commit probes (`Aarch64StackProbe`), callee-saved register transfers,
// and frame/pointer memory accesses. When a frame exceeds one stack page, we
// step `sp` down in `probe.interval_bytes` granules (4 KiB on Linux/Windows,
// 16 KiB on Darwin) and touch each newly entered page with `ldr xzr, [sp]` so
// guard pages commit in order before any slot save writes past them.
//
// Large frames split into an upper allocation (holding the callee-saved slots
// within the 504-byte signed-offset `stp`/`ldp` and Windows ARM64 `.xdata`
// reach) and a lower allocation emitted after the saves. Every emitted prologue
// and epilogue word appends a matching `FrameProtocolStep` unwind record so
// image writers emit `.eh_frame`/`.xdata`/compact-unwind directly without
// re-decoding these bytes.

// Planning and validation of `Aarch64FrameProtocolPlan` live in
// `target_aarch64::frame_protocol`; this module owns the AArch64 word emission
// and unwind step recording.

use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    EncodedFrameProtocol, FrameProtocolEffect, FrameProtocolSteps,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
pub use target_aarch64::frame_protocol::*;

use crate::immediate_offset::{
    ADD_IMMEDIATE, SUBTRACT_IMMEDIATE, address_word_count_for, aligned_frame_address_bytes,
    append_address_bytes, append_page_step_bytes,
};

pub fn encode_planned_aapcs64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    plan: &Aarch64FrameProtocolPlan,
) -> Result<EncodedFrameProtocol, Aarch64FrameProtocolError> {
    if model.identity() != plan.model() {
        return Err(Aarch64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let frame_size_bytes = plan.frame_size_bytes();
    let lower_bytes = plan.split_lower_bytes();
    let upper_bytes = frame_size_bytes - lower_bytes;
    let probe = plan.probe();
    let slots = plan.slots();
    let scratch = plan.address_scratch();
    let cap_bytes = (slots.len() + (probe.touches as usize) * 2 + 4) * 4;
    let mut prologue = Vec::with_capacity(cap_bytes);
    let mut epilogue = Vec::with_capacity((slots.len() + 4) * 4);
    let mut prologue_steps = FrameProtocolSteps::default();
    let mut epilogue_steps = FrameProtocolSteps::default();
    append_frame_allocation(&mut prologue, &mut prologue_steps, upper_bytes, probe)?;
    let transfers = plan_slot_transfers(model, slots, lower_bytes)?;
    for transfer in &transfers {
        append_transfer(
            &mut prologue,
            &mut prologue_steps,
            *transfer,
            scratch,
            false,
        )?;
    }
    if lower_bytes != 0 {
        append_frame_allocation(&mut prologue, &mut prologue_steps, lower_bytes, probe)?;
    }
    if let Some(dit_offset) = plan.dit_save_offset_bytes() {
        let offset =
            u32::try_from(dit_offset).map_err(|_| Aarch64FrameProtocolError::OffsetOutOfRange)?;
        let enter_bytes = crate::encode_enter_dit_to_sp_displacement(offset)
            .map_err(|_| Aarch64FrameProtocolError::OffsetOutOfRange)?;
        let start = prologue.len();
        prologue.extend_from_slice(&enter_bytes);
        for word in 1..=(enter_bytes.len() / 4) {
            record(
                &mut prologue_steps,
                &prologue[..start + 4 * word],
                FrameProtocolEffect::Unchanged,
            )?;
        }
        let restore_bytes = crate::encode_restore_dit_from_sp_displacement(offset)
            .map_err(|_| Aarch64FrameProtocolError::OffsetOutOfRange)?;
        let epi_start = epilogue.len();
        epilogue.extend_from_slice(&restore_bytes);
        for word in 1..=(restore_bytes.len() / 4) {
            record(
                &mut epilogue_steps,
                &epilogue[..epi_start + 4 * word],
                FrameProtocolEffect::Unchanged,
            )?;
        }
    }
    if lower_bytes != 0 {
        append_stack_adjust(&mut epilogue, &mut epilogue_steps, lower_bytes, false)?;
    }
    for transfer in transfers.iter().rev() {
        append_transfer(&mut epilogue, &mut epilogue_steps, *transfer, scratch, true)?;
    }
    append_stack_adjust(&mut epilogue, &mut epilogue_steps, upper_bytes, false)?;
    Ok(EncodedFrameProtocol {
        prologue,
        epilogue,
        prologue_steps: prologue_steps.into_steps(),
        epilogue_steps: epilogue_steps.into_steps(),
    })
}

fn append_frame_allocation(
    prologue: &mut Vec<u8>,
    prologue_steps: &mut FrameProtocolSteps,
    bytes: u64,
    probe: Aarch64StackProbe,
) -> Result<(), Aarch64FrameProtocolError> {
    if probe.touches == 0 {
        return append_stack_adjust(prologue, prologue_steps, bytes, true);
    }
    let mut remaining = bytes;
    loop {
        let chunk = remaining.min(probe.interval_bytes);
        append_stack_adjust(prologue, prologue_steps, chunk, true)?;
        append_probe_touch(prologue);
        record(prologue_steps, prologue, FrameProtocolEffect::Unchanged)?;
        remaining -= chunk;
        if remaining == 0 {
            break;
        }
    }
    Ok(())
}

pub fn encode_aapcs64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    frame_size_bytes: u64,
    probe: Aarch64StackProbe,
    slots: &[Aarch64FrameSlot],
) -> Result<EncodedFrameProtocol, Aarch64FrameProtocolError> {
    encode_planned_aapcs64_frame_protocol(
        model,
        &plan_aapcs64_frame_protocol(model, frame_size_bytes, probe, slots)?,
    )
}

fn record(
    steps: &mut FrameProtocolSteps,
    bytes: &[u8],
    effect: FrameProtocolEffect,
) -> Result<(), Aarch64FrameProtocolError> {
    steps
        .push(bytes, effect)
        .ok_or(Aarch64FrameProtocolError::InvalidFrameSize)
}

#[derive(Debug, Clone, Copy)]
enum SlotTransfer {
    Single {
        register: Register,
        offset_bytes: u64,
    },
    Pair {
        first: Register,
        second: Register,
        offset_bytes: u64,
    },
}

fn pairable_registers(first: Register, second: Register) -> bool {
    // Only pair registers that both AArch64 signed-offset `stp`/`ldp` and
    // Windows ARM64 `.xdata` (`save_regp`, `save_lrpair`, `save_fplr`,
    // `save_fregp`) encode directly within `[sp, #0..=504]`.
    matches!(
        (first, second),
        (Register::X(first_index @ 19..=27), Register::X(second_index)) if second_index == first_index + 1
    ) || matches!(
        (first, second),
        (Register::X(first_index @ 19..=27), Register::X(30)) if (first_index - 19).is_multiple_of(2)
    ) || matches!((first, second), (Register::X(29), Register::X(30)))
        || matches!(
            (first, second),
            (Register::D(first_index @ 8..=14), Register::D(second_index)) if second_index == first_index + 1
        )
}

fn plan_slot_transfers(
    model: &ValidatedPhysicalRegisterModel,
    slots: &[Aarch64FrameSlot],
    lower_bytes: u64,
) -> Result<Vec<SlotTransfer>, Aarch64FrameProtocolError> {
    let mut transfers = Vec::with_capacity(slots.len());
    let mut index = 0;
    let mut cached_next: Option<Register> = None;
    while index < slots.len() {
        let first = match cached_next.take() {
            Some(reg) => reg,
            None => register(model, slots[index].view)?,
        };
        let offset_bytes = slots[index].offset_bytes - lower_bytes;
        if index + 1 < slots.len() {
            let next_offset = slots[index + 1].offset_bytes - lower_bytes;
            if next_offset == offset_bytes + 8 && offset_bytes <= MAX_DIRECT_SAVE_OFFSET_BYTES {
                let second = register(model, slots[index + 1].view)?;
                if pairable_registers(first, second) {
                    transfers.push(SlotTransfer::Pair {
                        first,
                        second,
                        offset_bytes,
                    });
                    index += 2;
                    continue;
                }
                cached_next = Some(second);
            }
        }
        transfers.push(SlotTransfer::Single {
            register: first,
            offset_bytes,
        });
        index += 1;
    }
    Ok(transfers)
}

fn machine_register(register: Register) -> MachineRegister {
    match register {
        Register::X(number) => MachineRegister::Aarch64X(number),
        Register::D(number) | Register::Q(number) => MachineRegister::Aarch64V(number),
    }
}

/// Save or reload one slot or one adjacent pair. A single slot beyond the scaled
/// 12-bit displacement first forms its address in the scratch register; those
/// words change nothing an unwinder restores, and the final store or load moves
/// the register.
fn append_transfer(
    bytes: &mut Vec<u8>,
    steps: &mut FrameProtocolSteps,
    transfer: SlotTransfer,
    scratch: Option<u8>,
    load: bool,
) -> Result<(), Aarch64FrameProtocolError> {
    match transfer {
        SlotTransfer::Single {
            register: saved,
            offset_bytes,
        } => {
            let start = bytes.len();
            append_memory(bytes, saved, offset_bytes, scratch, load)?;
            let words = (bytes.len() - start) / 4;
            for word in 1..words {
                record(
                    steps,
                    &bytes[..start + 4 * word],
                    FrameProtocolEffect::Unchanged,
                )?;
            }
            record(
                steps,
                bytes,
                FrameProtocolEffect::Register {
                    register: machine_register(saved),
                    frame_offset_bytes: u32::try_from(offset_bytes)
                        .map_err(|_| Aarch64FrameProtocolError::OffsetOutOfRange)?,
                },
            )
        }
        SlotTransfer::Pair {
            first,
            second,
            offset_bytes,
        } => {
            append_pair_memory(bytes, first, second, offset_bytes, load)?;
            record(
                steps,
                bytes,
                FrameProtocolEffect::RegisterPair {
                    first: machine_register(first),
                    second: machine_register(second),
                    frame_offset_bytes: u32::try_from(offset_bytes)
                        .map_err(|_| Aarch64FrameProtocolError::OffsetOutOfRange)?,
                },
            )
        }
    }
}

fn append_pair_memory(
    bytes: &mut Vec<u8>,
    first: Register,
    second: Register,
    offset_bytes: u64,
    load: bool,
) -> Result<(), Aarch64FrameProtocolError> {
    if !offset_bytes.is_multiple_of(8) || offset_bytes > MAX_DIRECT_SAVE_OFFSET_BYTES {
        return Err(Aarch64FrameProtocolError::OffsetOutOfRange);
    }
    let imm7 = (offset_bytes / 8) as u32;
    let (base, rt1, rt2) = match (first, second) {
        (Register::X(rt1), Register::X(rt2)) => {
            (if load { 0xa940_0000 } else { 0xa900_0000 }, rt1, rt2)
        }
        (Register::D(rt1), Register::D(rt2)) => {
            (if load { 0x6d40_0000 } else { 0x6d00_0000 }, rt1, rt2)
        }
        _ => return Err(Aarch64FrameProtocolError::NonCanonicalSlots),
    };
    append_word(
        bytes,
        base | (imm7 << 15) | (u32::from(rt2) << 10) | (31 << 5) | u32::from(rt1),
    );
    Ok(())
}

// `ldr xzr, [sp]`: touches the newly entered stack page to trigger guard-page
// commitment without modifying any register or memory.
fn append_probe_touch(bytes: &mut Vec<u8>) {
    append_word(bytes, 0xf940_03ff);
}

fn append_stack_adjust(
    bytes: &mut Vec<u8>,
    steps: &mut FrameProtocolSteps,
    amount: u64,
    subtract: bool,
) -> Result<(), Aarch64FrameProtocolError> {
    let opcode = if subtract {
        SUBTRACT_IMMEDIATE
    } else {
        ADD_IMMEDIATE
    };
    let mut remaining_pages = amount >> 12;
    while remaining_pages != 0 {
        let chunk = remaining_pages.min(4095);
        let word = opcode | (1 << 22) | ((chunk as u32) << 10) | (31 << 5) | 31;
        append_word(bytes, word);
        record(
            steps,
            bytes,
            FrameProtocolEffect::AdjustStack {
                bytes: (chunk as u32) << 12,
            },
        )?;
        remaining_pages -= chunk;
    }
    let low = amount & 4095;
    if low != 0 {
        let word = opcode | ((low as u32) << 10) | (31 << 5) | 31;
        append_word(bytes, word);
        record(
            steps,
            bytes,
            FrameProtocolEffect::AdjustStack { bytes: low as u32 },
        )?;
    }
    Ok(())
}

fn append_memory(
    bytes: &mut Vec<u8>,
    register: Register,
    offset_bytes: u64,
    scratch: Option<u8>,
    load: bool,
) -> Result<(), Aarch64FrameProtocolError> {
    append_sized_memory(bytes, register, 31, offset_bytes, scratch, 8, load)
}

pub fn encode_aarch64_frame_memory(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
    byte_size: u8,
    load: bool,
    address_scratch: RegisterViewId,
) -> Result<Vec<u8>, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    let value_register = register(model, view)?;
    let Register::X(scratch) = register(model, address_scratch)? else {
        return Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(
            address_scratch,
        ));
    };
    if !load && matches!(value_register, Register::X(number) if number == scratch) {
        return Err(Aarch64FrameProtocolError::NonCanonicalSlots);
    }
    let mut bytes = Vec::with_capacity(4);
    append_sized_memory(
        &mut bytes,
        value_register,
        31,
        u64::from(offset_bytes),
        Some(scratch),
        byte_size,
        load,
    )?;
    Ok(bytes)
}

pub fn encode_aarch64_pointer_memory(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    base: RegisterViewId,
    offset_bytes: u32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    let value_register = register(model, view)?;
    let Register::X(base_register) = register(model, base)? else {
        return Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(base));
    };
    if matches!(value_register, Register::X(number) if number == base_register) {
        return Err(Aarch64FrameProtocolError::NonCanonicalSlots);
    }
    let mut bytes = Vec::with_capacity(4);
    append_sized_memory(
        &mut bytes,
        value_register,
        base_register,
        u64::from(offset_bytes),
        Some(base_register),
        byte_size,
        load,
    )?;
    Ok(bytes)
}

pub fn encode_aarch64_frame_address(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
) -> Result<Vec<u8>, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    let Register::X(destination) = register(model, view)? else {
        return Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view));
    };
    let amount = u64::from(offset_bytes);
    let mut bytes =
        Vec::with_capacity((address_word_count_for(destination, 31, amount) as usize) * 4);
    append_address_bytes(&mut bytes, destination, 31, amount);
    Ok(bytes)
}

pub fn encode_aarch64_aligned_frame_address(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
    alignment_bytes: u16,
    member_offset_bytes: u32,
) -> Result<Vec<u8>, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    let Register::X(destination) = register(model, view)? else {
        return Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view));
    };
    aligned_frame_address_bytes(
        destination,
        offset_bytes,
        alignment_bytes,
        member_offset_bytes,
    )
    .ok_or(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view))
}

pub fn encode_aarch64_integer_constant(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    value: u64,
) -> Result<Vec<u8>, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    let Register::X(destination) = register(model, view)? else {
        return Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view));
    };
    let mut words = Vec::with_capacity(4);
    crate::selected_form_encoding::movn_materialization::append_canonical_materialization(
        &mut words,
        destination,
        value,
    );
    let mut bytes = Vec::with_capacity(words.len() * 4);
    for word in words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    Ok(bytes)
}

fn append_sized_memory(
    bytes: &mut Vec<u8>,
    register: Register,
    base_register: u8,
    offset_bytes: u64,
    scratch: Option<u8>,
    byte_size: u8,
    load: bool,
) -> Result<(), Aarch64FrameProtocolError> {
    let naturally_aligned = offset_bytes.is_multiple_of(u64::from(byte_size.max(1)));
    if !matches!(byte_size, 1 | 2 | 4 | 8 | 16)
        || (matches!(register, Register::Q(_)) && !naturally_aligned)
    {
        return Err(Aarch64FrameProtocolError::OffsetOutOfRange);
    }
    let (base_register, displacement) = if !naturally_aligned {
        // A composite's internal carrier can have weaker alignment than a
        // transfer word. Preserve its exact byte address instead of truncating
        // the scaled displacement or refusing an otherwise valid copy. The
        // caller reserves this scratch and rejects stores that would clobber
        // their own source while forming the address.
        let scratch = scratch.ok_or(Aarch64FrameProtocolError::NonCanonicalSlots)?;
        append_address_bytes(bytes, scratch, base_register, offset_bytes);
        (scratch, 0)
    } else if offset_bytes / u64::from(byte_size) <= 4095 {
        (base_register, offset_bytes)
    } else {
        let scratch = scratch.ok_or(Aarch64FrameProtocolError::NonCanonicalSlots)?;
        append_page_step_bytes(
            bytes,
            ADD_IMMEDIATE,
            scratch,
            base_register,
            offset_bytes >> 12,
        );
        (scratch, offset_bytes & 4095)
    };
    let scaled = (displacement / u64::from(byte_size)) as u32;
    let (base, number) = match (register, byte_size) {
        (Register::X(number), 1) => (0x3900_0000, number),
        (Register::X(number), 2) => (0x7900_0000, number),
        (Register::X(number), 4) => (0xb900_0000, number),
        (Register::X(number), 8) => (0xf900_0000, number),
        (Register::D(number), 4) => (0xbd00_0000, number),
        (Register::D(number), 8) => (0xfd00_0000, number),
        (Register::Q(number), 16) => (0x3d80_0000, number),
        _ => return Err(Aarch64FrameProtocolError::OffsetOutOfRange),
    };
    let base = base | if load { 1 << 22 } else { 0 };
    append_word(
        bytes,
        base | (scaled << 10) | (u32::from(base_register) << 5) | u32::from(number),
    );
    Ok(())
}

fn append_word(bytes: &mut Vec<u8>, word: u32) {
    crate::codec_bytes::push_encoded(bytes, word.to_le_bytes());
}

#[cfg(test)]
mod tests;
