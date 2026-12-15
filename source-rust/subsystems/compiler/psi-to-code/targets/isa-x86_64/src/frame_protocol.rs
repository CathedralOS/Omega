/*
We encode and validate x86-64 fixed-frame stack transport, 4 KiB page-granule
stack-commit probes (`X86_64StackProbe`), callee-saved slot save/restore
(`X86_64FrameSlot`), over-aligned frame home rounding, and pointer memory
accesses across System V AMD64 and Microsoft x64 frames. Each prologue and
epilogue instruction also records its unwind effect (`FrameProtocolStep`), so
image writers can describe the frame without decoding these bytes.
*/

use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    EncodedFrameProtocol, FrameProtocolEffect, FrameProtocolSteps,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
pub use target_x86_64::frame_protocol::*;

pub fn encode_planned_system_v_amd64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    plan: &X86_64FrameProtocolPlan,
) -> Result<EncodedFrameProtocol, X86_64FrameProtocolError> {
    if model.identity() != plan.model() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let frame_size_bytes = plan.frame_size_bytes();
    let probe = plan.probe();
    let slots = plan.slots();
    let push_suffix_start = if probe.touches == 0 {
        let mut expected_end = frame_size_bytes;
        let mut start = slots.len();
        for (index, slot) in slots.iter().enumerate().rev() {
            if slot.size_bytes != 8
                || slot.offset_bytes.checked_add(8) != Some(expected_end)
                || xmm_register_code(model, slot.view)?.is_some()
            {
                break;
            }
            let _ = register_code(model, slot.view)?;
            expected_end = slot.offset_bytes;
            start = index;
        }
        start
    } else {
        slots.len()
    };
    let (mov_slots, push_slots) = slots.split_at(push_suffix_start);
    let remaining_frame_bytes = frame_size_bytes - (push_slots.len() as u64) * 8;
    let mut prologue =
        Vec::with_capacity(slots.len() * 10 + 16 + usize::from(probe.touches > 0) * 16);
    let mut epilogue = Vec::with_capacity(slots.len() * 10 + 16);
    let mut prologue_steps = FrameProtocolSteps::default();
    let mut epilogue_steps = FrameProtocolSteps::default();
    if probe.touches == 0 {
        for slot in push_slots.iter().rev() {
            let code = register_code(model, slot.view)?;
            append_push_pop_register(&mut prologue, &mut prologue_steps, code, false)?;
        }
        append_stack_adjust(
            &mut prologue,
            &mut prologue_steps,
            remaining_frame_bytes,
            true,
        )?;
    } else {
        let mut remaining = frame_size_bytes;
        loop {
            let chunk = remaining.min(X86_64_STACK_PROBE_INTERVAL_BYTES);
            append_stack_adjust(&mut prologue, &mut prologue_steps, chunk, true)?;
            prologue.extend_from_slice(&[0x80, 0x3c, 0x24, 0x00]);
            record(
                &mut prologue_steps,
                &prologue,
                FrameProtocolEffect::Unchanged,
            )?;
            remaining -= chunk;
            if remaining == 0 {
                break;
            }
        }
    }
    for slot in mov_slots {
        if let Some(xmm) = xmm_register_code(model, slot.view)? {
            if slot.size_bytes != 16 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let offset = i32::try_from(slot.offset_bytes)
                .map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
            append_xmm_memory_signed(&mut prologue, xmm, 4, offset, 16, false, false)?;
            record(
                &mut prologue_steps,
                &prologue,
                FrameProtocolEffect::Register {
                    register: MachineRegister::X86Xmm(xmm),
                    frame_offset_bytes: offset as u32,
                },
            )?;
        } else {
            if slot.size_bytes != 8 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let code = register_code(model, slot.view)?;
            append_register_memory(&mut prologue, code, slot.offset_bytes, false)?;
            record(&mut prologue_steps, &prologue, saved_register(code, slot)?)?;
        }
    }
    for slot in mov_slots.iter().rev() {
        if let Some(xmm) = xmm_register_code(model, slot.view)? {
            if slot.size_bytes != 16 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let offset = i32::try_from(slot.offset_bytes)
                .map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
            append_xmm_memory_signed(&mut epilogue, xmm, 4, offset, 16, true, false)?;
            record(
                &mut epilogue_steps,
                &epilogue,
                FrameProtocolEffect::Register {
                    register: MachineRegister::X86Xmm(xmm),
                    frame_offset_bytes: offset as u32,
                },
            )?;
        } else {
            if slot.size_bytes != 8 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let code = register_code(model, slot.view)?;
            append_register_memory(&mut epilogue, code, slot.offset_bytes, true)?;
            record(&mut epilogue_steps, &epilogue, saved_register(code, slot)?)?;
        }
    }
    append_stack_adjust(
        &mut epilogue,
        &mut epilogue_steps,
        remaining_frame_bytes,
        false,
    )?;
    for slot in push_slots {
        let code = register_code(model, slot.view)?;
        append_push_pop_register(&mut epilogue, &mut epilogue_steps, code, true)?;
    }
    Ok(EncodedFrameProtocol {
        prologue,
        epilogue,
        prologue_steps: prologue_steps.into_steps(),
        epilogue_steps: epilogue_steps.into_steps(),
    })
}

pub fn encode_system_v_amd64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    frame_size_bytes: u64,
    probe: X86_64StackProbe,
    slots: &[X86_64FrameSlot],
) -> Result<EncodedFrameProtocol, X86_64FrameProtocolError> {
    encode_planned_system_v_amd64_frame_protocol(
        model,
        &plan_system_v_amd64_frame_protocol(model, frame_size_bytes, probe, slots)?,
    )
}

fn record(
    steps: &mut FrameProtocolSteps,
    bytes: &[u8],
    effect: FrameProtocolEffect,
) -> Result<(), X86_64FrameProtocolError> {
    steps
        .push(bytes, effect)
        .ok_or(X86_64FrameProtocolError::InvalidFrameSize)
}

fn machine_register(code: u8) -> MachineRegister {
    const REGISTERS: [MachineRegister; 16] = [
        MachineRegister::X86Rax,
        MachineRegister::X86Rcx,
        MachineRegister::X86Rdx,
        MachineRegister::X86Rbx,
        MachineRegister::X86Rsp,
        MachineRegister::X86Rbp,
        MachineRegister::X86Rsi,
        MachineRegister::X86Rdi,
        MachineRegister::X86R8,
        MachineRegister::X86R9,
        MachineRegister::X86R10,
        MachineRegister::X86R11,
        MachineRegister::X86R12,
        MachineRegister::X86R13,
        MachineRegister::X86R14,
        MachineRegister::X86R15,
    ];
    REGISTERS[usize::from(code & 15)]
}

fn saved_register(
    code: u8,
    slot: &X86_64FrameSlot,
) -> Result<FrameProtocolEffect, X86_64FrameProtocolError> {
    Ok(FrameProtocolEffect::Register {
        register: machine_register(code),
        frame_offset_bytes: u32::try_from(slot.offset_bytes)
            .map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?,
    })
}

fn append_push_pop_register(
    bytes: &mut Vec<u8>,
    steps: &mut FrameProtocolSteps,
    code: u8,
    pop: bool,
) -> Result<(), X86_64FrameProtocolError> {
    if code >= 8 {
        bytes.push(0x41);
    }
    let base = if pop { 0x58 } else { 0x50 };
    bytes.push(base | (code & 7));
    record(
        steps,
        bytes,
        FrameProtocolEffect::PushPopRegister {
            register: machine_register(code),
        },
    )
}

fn xmm_register_code(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Result<Option<u8>, X86_64FrameProtocolError> {
    let name = model
        .model()
        .view(view)
        .map(|row| row.name.as_str())
        .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    let Some(number) = name.strip_prefix("xmm") else {
        return Ok(None);
    };
    let number = number
        .parse::<u8>()
        .ok()
        .filter(|number| *number < 16)
        .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    Ok(Some(number))
}

fn register_code(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Result<u8, X86_64FrameProtocolError> {
    let name = model
        .model()
        .view(view)
        .map(|row| row.name.as_str())
        .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    let code = match name {
        "rax" => 0,
        "rcx" => 1,
        "rdx" => 2,
        "rbx" => 3,
        "rbp" => 5,
        "rsi" => 6,
        "rdi" => 7,
        "r8" => 8,
        "r9" => 9,
        "r10" => 10,
        "r11" => 11,
        "r12" => 12,
        "r13" => 13,
        "r14" => 14,
        "r15" => 15,
        _ => return Err(X86_64FrameProtocolError::UnknownOrUnsupportedView(view)),
    };
    Ok(code)
}

fn append_stack_adjust(
    bytes: &mut Vec<u8>,
    steps: &mut FrameProtocolSteps,
    amount: u64,
    subtract: bool,
) -> Result<(), X86_64FrameProtocolError> {
    if amount == 0 {
        return Ok(());
    }
    let operation = if subtract { 0xec } else { 0xc4 };
    let amount = i32::try_from(amount).map_err(|_| X86_64FrameProtocolError::InvalidFrameSize)?;
    if amount <= 127 {
        bytes.extend_from_slice(&[0x48, 0x83, operation, amount as u8]);
    } else {
        bytes.extend_from_slice(&[0x48, 0x81, operation]);
        crate::codec_bytes::push_encoded(bytes, amount.to_le_bytes());
    }
    record(
        steps,
        bytes,
        FrameProtocolEffect::AdjustStack {
            bytes: amount as u32,
        },
    )
}

fn append_register_memory(
    bytes: &mut Vec<u8>,
    register: u8,
    offset: u64,
    load: bool,
) -> Result<(), X86_64FrameProtocolError> {
    let rex = 0x48 | ((register >> 3) << 2);
    bytes.push(rex);
    bytes.push(if load { 0x8b } else { 0x89 });
    let low = register & 7;
    if offset == 0 {
        bytes.push((low << 3) | 0x04);
        bytes.push(0x24);
    } else if offset <= 127 {
        bytes.push(0x40 | (low << 3) | 0x04);
        bytes.push(0x24);
        bytes.push(offset as u8);
    } else {
        let offset =
            u32::try_from(offset).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
        if offset > i32::MAX as u32 {
            return Err(X86_64FrameProtocolError::OffsetOutOfRange);
        }
        bytes.push(0x80 | (low << 3) | 0x04);
        bytes.push(0x24);
        crate::codec_bytes::push_encoded(bytes, offset.to_le_bytes());
    }
    Ok(())
}

pub fn encode_x86_64_frame_memory(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    let displacement =
        i32::try_from(offset_bytes).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
    encode_frame_memory_signed(model, view, displacement, byte_size, load)
}

pub(crate) fn encode_frame_memory_signed(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    encode_memory_signed(model, view, 4, displacement, byte_size, load, false)
}

pub(crate) fn encode_vex_frame_memory_signed(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    encode_memory_signed(model, view, 4, displacement, byte_size, load, true)
}

pub fn encode_x86_64_pointer_memory(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    base: RegisterViewId,
    offset_bytes: u32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    let displacement =
        i32::try_from(offset_bytes).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
    encode_memory_signed(
        model,
        view,
        register_code(model, base)?,
        displacement,
        byte_size,
        load,
        false,
    )
}

pub(crate) fn encode_vex_pointer_memory(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    base: RegisterViewId,
    offset_bytes: u32,
    byte_size: u8,
    load: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    let displacement =
        i32::try_from(offset_bytes).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
    encode_memory_signed(
        model,
        view,
        register_code(model, base)?,
        displacement,
        byte_size,
        load,
        true,
    )
}

fn append_xmm_memory_signed(
    bytes: &mut Vec<u8>,
    number: u8,
    base: u8,
    displacement: i32,
    byte_size: u8,
    load: bool,
    vex_xmm: bool,
) -> Result<(), X86_64FrameProtocolError> {
    if vex_xmm {
        let pp: u8 = match byte_size {
            4 => 2,  // F3: vmovss
            8 => 3,  // F2: vmovsd
            16 => 0, // none: vmovups
            _ => {
                return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                    byte_size,
                ));
            }
        };
        let r_inv = (!(number >> 3) & 1) << 7;
        if base < 8 {
            bytes.extend_from_slice(&[0xc5, r_inv | 0x78 | pp]);
        } else {
            let b_inv = (!(base >> 3) & 1) << 5;
            bytes.extend_from_slice(&[0xc4, r_inv | 0x40 | b_inv | 0x01, 0x78 | pp]);
        }
        bytes.push(if load { 0x10 } else { 0x11 });
    } else {
        // Use baseline SSE2 movss/movsd/movups so frame preservation and
        // UEFI entry prologues execute cleanly when CR4.OSXSAVE is clear.
        let prefix = match byte_size {
            4 => Some(0xf3),
            8 => Some(0xf2),
            16 => None,
            _ => {
                return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                    byte_size,
                ));
            }
        };
        if let Some(prefix) = prefix {
            bytes.push(prefix);
        }
        let rex = 0x40 | ((number >> 3) << 2) | (base >> 3);
        if rex != 0x40 {
            bytes.push(rex);
        }
        bytes.extend_from_slice(&[0x0f, if load { 0x10 } else { 0x11 }]);
    }
    append_signed_memory_operand(bytes, number, base, displacement);
    Ok(())
}

fn encode_memory_signed(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    base: u8,
    displacement: i32,
    byte_size: u8,
    load: bool,
    vex_xmm: bool,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let name = model
        .model()
        .view(view)
        .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?
        .name
        .as_str();
    let mut bytes = Vec::with_capacity(12);
    if let Some(number) = name.strip_prefix("xmm") {
        let number = number
            .parse::<u8>()
            .ok()
            .filter(|number| *number < 16)
            .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
        append_xmm_memory_signed(
            &mut bytes,
            number,
            base,
            displacement,
            byte_size,
            load,
            vex_xmm,
        )?;
        return Ok(bytes);
    }
    let register = register_code(model, view)?;
    if !matches!(byte_size, 1 | 2 | 4 | 8) {
        return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
            byte_size,
        ));
    }
    if byte_size == 2 && !load {
        bytes.push(0x66);
    }
    let rex = 0x40 | ((register >> 3) << 2) | (base >> 3) | if byte_size == 8 { 8 } else { 0 };
    if rex != 0x40 || (byte_size == 1 && !load && register >= 4) {
        bytes.push(rex);
    }
    match (load, byte_size) {
        (true, 1) => bytes.extend_from_slice(&[0x0f, 0xb6]),
        (true, 2) => bytes.extend_from_slice(&[0x0f, 0xb7]),
        (true, 4 | 8) => bytes.push(0x8b),
        (false, 1) => bytes.push(0x88),
        (false, _) => bytes.push(0x89),
        _ => {
            return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                byte_size,
            ));
        }
    }
    append_signed_memory_operand(&mut bytes, register, base, displacement);
    Ok(bytes)
}

fn append_memory_operand(
    bytes: &mut Vec<u8>,
    register: u8,
    base: u8,
    offset_bytes: u32,
) -> Result<(), X86_64FrameProtocolError> {
    let disp =
        i32::try_from(offset_bytes).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
    append_signed_memory_operand(bytes, register, base, disp);
    Ok(())
}

/// Appends canonical shortest ModRM (+ SIB for RSP/R12) + disp0/disp8/disp32.
/// RBP and R13 require an explicit displacement even at offset 0.
fn append_signed_memory_operand(bytes: &mut Vec<u8>, register: u8, base: u8, disp: i32) {
    let mode = if disp == 0 && base & 7 != 5 {
        0
    } else if i8::try_from(disp).is_ok() {
        1
    } else {
        2
    };
    bytes.push((mode << 6) | ((register & 7) << 3) | (base & 7));
    if base & 7 == 4 {
        bytes.push(0x24);
    }
    match mode {
        0 => {}
        1 => bytes.push(disp as u8),
        _ => bytes.extend_from_slice(&disp.to_le_bytes()),
    }
}

pub fn encode_x86_64_frame_address(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    let displacement =
        i32::try_from(offset_bytes).map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
    encode_frame_address_signed(model, view, displacement)
}

pub(crate) fn encode_frame_address_signed(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let register = register_code(model, view)?;
    let mut bytes = Vec::with_capacity(8);
    bytes.extend_from_slice(&[0x48 | ((register >> 3) << 2), 0x8d]);
    append_signed_memory_operand(&mut bytes, register, 4, displacement);
    Ok(bytes)
}

pub fn encode_x86_64_aligned_frame_address(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    offset_bytes: u32,
    alignment_bytes: u16,
    member_offset_bytes: u32,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    if alignment_bytes <= 16
        || !alignment_bytes.is_power_of_two()
        || !offset_bytes.is_multiple_of(16)
    {
        return Err(X86_64FrameProtocolError::NonCanonicalSlots);
    }
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let rounded_offset = offset_bytes
        .checked_add(u32::from(alignment_bytes - 1))
        .and_then(|v| i32::try_from(v).ok())
        .ok_or(X86_64FrameProtocolError::OffsetOutOfRange)?;
    let register = register_code(model, view)?;
    let mut bytes = Vec::with_capacity(if member_offset_bytes != 0 { 24 } else { 16 });
    bytes.extend_from_slice(&[0x48 | ((register >> 3) << 2), 0x8d]);
    append_signed_memory_operand(&mut bytes, register, 4, rounded_offset);
    bytes.extend_from_slice(&[0x48 | (register >> 3), 0x81, 0xe0 | (register & 7)]);
    bytes.extend_from_slice(&(!u32::from(alignment_bytes - 1)).to_le_bytes());
    if member_offset_bytes != 0 {
        bytes.extend_from_slice(&[0x48 | ((register >> 3) << 2) | (register >> 3), 0x8d]);
        append_memory_operand(&mut bytes, register, register, member_offset_bytes)?;
    }
    Ok(bytes)
}

#[cfg(test)]
pub(crate) fn validate_frame_address(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
    alignment_bytes: u16,
    member_offset_bytes: u32,
    bytes: &[u8],
) -> bool {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return false;
    }
    let Ok(register) = register_code(model, view) else {
        return false;
    };
    if alignment_bytes == 1 {
        return decode_address_step(bytes, register, 4) == Some((displacement, bytes.len()));
    }
    if alignment_bytes <= 16
        || !alignment_bytes.is_power_of_two()
        || displacement < 0
        || !(displacement as u32).is_multiple_of(16)
    {
        return false;
    }
    let Some(rounded_offset) = displacement.checked_add(i32::from(alignment_bytes - 1)) else {
        return false;
    };
    let Some((decoded_rounded, step1_len)) = decode_address_step(bytes, register, 4) else {
        return false;
    };
    if decoded_rounded != rounded_offset || bytes.len() < step1_len + 7 {
        return false;
    }
    if bytes[step1_len..step1_len + 3] != [0x48 | (register >> 3), 0x81, 0xe0 | (register & 7)]
        || u32::from_le_bytes([
            bytes[step1_len + 3],
            bytes[step1_len + 4],
            bytes[step1_len + 5],
            bytes[step1_len + 6],
        ]) != !u32::from(alignment_bytes - 1)
    {
        return false;
    }
    let rest = &bytes[step1_len + 7..];
    if member_offset_bytes == 0 {
        rest.is_empty()
    } else {
        i32::try_from(member_offset_bytes)
            .ok()
            .is_some_and(|member| {
                decode_address_step(rest, register, register) == Some((member, rest.len()))
            })
    }
}

#[cfg(test)]
fn decode_address_step(bytes: &[u8], register: u8, base: u8) -> Option<(i32, usize)> {
    if bytes.len() < 3
        || bytes[0] != 0x48 | ((register >> 3) << 2) | (base >> 3)
        || bytes[1] != 0x8d
    {
        return None;
    }
    let modrm = bytes[2];
    if ((modrm >> 3) & 7) != (register & 7) || (modrm & 7) != (base & 7) {
        return None;
    }
    let sib = if base & 7 == 4 {
        if bytes.get(3) != Some(&0x24) {
            return None;
        }
        1
    } else {
        0
    };
    match modrm >> 6 {
        0 => {
            if base & 7 == 5 {
                None
            } else {
                Some((0, 3 + sib))
            }
        }
        1 => {
            let disp = i32::from(*bytes.get(3 + sib)? as i8);
            if disp == 0 && base & 7 != 5 {
                None
            } else {
                Some((disp, 4 + sib))
            }
        }
        2 => {
            let end = 7 + sib;
            let disp = i32::from_le_bytes(bytes.get(3 + sib..end)?.try_into().ok()?);
            if i8::try_from(disp).is_ok() {
                None
            } else {
                Some((disp, end))
            }
        }
        _ => None,
    }
}

#[cfg(test)]
pub(crate) fn decode_pointer_store_suffix<'bytes>(
    model: &ValidatedPhysicalRegisterModel,
    value: RegisterViewId,
    base: RegisterViewId,
    bytes: &'bytes [u8],
) -> Option<&'bytes [u8]> {
    let value = register_code(model, value).ok()?;
    let base = register_code(model, base).ok()?;
    let rex = 0x48 | ((value >> 3) << 2) | (base >> 3);
    let mut expected = [0u8; 4];
    let len = if base & 7 == 4 {
        expected = [rex, 0x89, ((value & 7) << 3) | 4, 0x24];
        4
    } else if base & 7 == 5 {
        expected = [rex, 0x89, 0x40 | ((value & 7) << 3) | 5, 0];
        4
    } else {
        expected[..3].copy_from_slice(&[rex, 0x89, ((value & 7) << 3) | (base & 7)]);
        3
    };
    bytes.strip_suffix(&expected[..len])
}

pub fn encode_x86_64_integer_constant(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    value: u64,
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let register = register_code(model, view)?;
    let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_le_bytes();
    Ok(vec![
        0x48 | (register >> 3),
        0xb8 | (register & 7),
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
    ])
}

#[cfg(test)]
mod tests;
