// Encodes x86-64 fixed-frame prologues/epilogues with per-instruction unwind
// steps, 4 KiB stack-commit probes, over-aligned frame addresses, and
// frame/pointer memory transfers for System V AMD64 and Microsoft x64.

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
    let use_vex_xmm_saves = plan.use_vex_xmm_saves();
    // On unprobed frames, contiguous 8-byte GPR slots packed at the top of the
    // frame can use 1-2 byte `push`/`pop` instead of `sub rsp` + `mov [rsp+d]`.
    // Probed frames keep `mov` saves so every 4 KiB guard page is touched first.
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
    } else if probe.touches >= 4 {
        // Four inline touches need at least 41 bytes. The loop needs 39.
        append_probe_loop(&mut prologue, &mut prologue_steps, frame_size_bytes)?;
    } else {
        let mut remaining = frame_size_bytes;
        loop {
            let chunk = remaining.min(X86_64_STACK_PROBE_INTERVAL_BYTES);
            append_stack_adjust(&mut prologue, &mut prologue_steps, chunk, true)?;
            // `cmp byte ptr [rsp], 0`: touches the guard page to commit stack
            // memory without modifying the stack word or clobbering a register.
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
            if xmm >= 16 || slot.size_bytes != 16 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let offset = i32::try_from(slot.offset_bytes)
                .map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
            if use_vex_xmm_saves {
                append_vex_xmm_memory_signed(&mut prologue, xmm, 4, offset, false);
            } else {
                append_xmm_memory_signed(&mut prologue, xmm, 4, offset, 16, false)?;
            }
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
            if xmm >= 16 || slot.size_bytes != 16 {
                return Err(X86_64FrameProtocolError::NonCanonicalSlots);
            }
            let offset = i32::try_from(slot.offset_bytes)
                .map_err(|_| X86_64FrameProtocolError::OffsetOutOfRange)?;
            if use_vex_xmm_saves {
                append_vex_xmm_memory_signed(&mut epilogue, xmm, 4, offset, true);
            } else {
                append_xmm_memory_signed(&mut epilogue, xmm, 4, offset, 16, true)?;
            }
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

// Keep RSP fixed across the back edge so every instruction has a single
// unwind state. RCX may carry an argument. Save it in the first word of
// the frame, restore it before committing the balance, then touch the exact
// frame bottom. The loop covers only page boundaries strictly above it.
fn append_probe_loop(
    bytes: &mut Vec<u8>,
    steps: &mut FrameProtocolSteps,
    frame_size: u64,
) -> Result<(), X86_64FrameProtocolError> {
    let interval = X86_64_STACK_PROBE_INTERVAL_BYTES;
    let last = (frame_size - 1) / interval * interval;
    let limit = -i32::try_from(last).map_err(|_| X86_64FrameProtocolError::InvalidFrameSize)?;
    bytes.push(0x51); // push rcx
    record(steps, bytes, FrameProtocolEffect::AdjustStack { bytes: 8 })?;
    let unchanged = FrameProtocolEffect::Unchanged;
    bytes.extend_from_slice(&[0x31, 0xc9]); // xor ecx, ecx
    record(steps, bytes, unchanged)?;
    bytes.extend_from_slice(&[0x48, 0x81, 0xe9]); // sub rcx, 4096
    crate::codec_bytes::push_encoded(bytes, (interval as u32).to_le_bytes());
    record(steps, bytes, unchanged)?;
    bytes.extend_from_slice(&[0x80, 0x7c, 0x0c, 8, 0]); // cmp byte [rsp + rcx + 8], 0
    record(steps, bytes, unchanged)?;
    bytes.extend_from_slice(&[0x48, 0x81, 0xf9]); // cmp rcx, limit
    crate::codec_bytes::push_encoded(bytes, limit.to_le_bytes());
    record(steps, bytes, unchanged)?;
    bytes.extend_from_slice(&[0x75, 0xeb]); // jne to sub rcx
    record(steps, bytes, unchanged)?;
    bytes.extend_from_slice(&[0x48, 0x8b, 0x0c, 0x24]); // mov rcx, [rsp]
    record(steps, bytes, unchanged)?;
    append_stack_adjust(bytes, steps, frame_size - 8, true)?;
    bytes.extend_from_slice(&[0x80, 0x3c, 0x24, 0]); // cmp byte [rsp], 0
    record(steps, bytes, unchanged)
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
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    model
        .model()
        .view(view)
        .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    Ok(target_x86_64::X86VectorBank::Xmm.encoding(model, view))
}

fn register_code(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Result<u8, X86_64FrameProtocolError> {
    use calling_conventions::MachineRegister;
    let unsupported = X86_64FrameProtocolError::UnknownOrUnsupportedView(view);
    match target_x86_64::x86_64_machine_register(model, view) {
        Some(MachineRegister::X86Rbp) => Ok(5),
        Some(register) => {
            target_x86_64::form_effects::normalized_foreign_call::x86_64_machine_register_encoding(
                register,
            )
            .ok_or(unsupported)
        }
        None => Err(unsupported),
    }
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
    encode_memory_signed(model, view, 4, displacement, byte_size, load)
}

pub(crate) fn encode_frame_memory_signed_into(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
    byte_size: u8,
    load: bool,
    bytes: &mut Vec<u8>,
) -> Result<(), X86_64FrameProtocolError> {
    encode_memory_signed_into(model, view, 4, displacement, byte_size, load, bytes)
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
    )
}

fn append_vex_xmm_memory_signed(
    bytes: &mut Vec<u8>,
    number: u8,
    base: u8,
    displacement: i32,
    load: bool,
) {
    // VEX.128.0F.WIG 10 /r (`vmovups xmm, m128`) or 11 /r (`vmovups m128, xmm`).
    // Used in AVX-proven Win64 prologues/epilogues so preserving `xmm6..xmm15`
    // does not trigger AVX-SSE transition penalties.
    let register_high = (number >> 3) & 1;
    let base_high = (base >> 3) & 1;
    let inverted_r = (!register_high & 1) << 7;
    if base_high == 0 {
        bytes.push(0xc5);
        bytes.push(inverted_r | 0x78);
    } else {
        let inverted_b = (!base_high & 1) << 5;
        bytes.push(0xc4);
        bytes.push(inverted_r | 0x40 | inverted_b | 0x01);
        bytes.push(0x78);
    }
    bytes.push(if load { 0x10 } else { 0x11 });
    append_signed_memory_operand(bytes, number, base, displacement);
}

fn append_xmm_memory_signed(
    bytes: &mut Vec<u8>,
    number: u8,
    base: u8,
    displacement: i32,
    byte_size: u8,
    load: bool,
) -> Result<(), X86_64FrameProtocolError> {
    // Spills, frame preservation and UEFI entry prologues must all work
    // on baseline x86-64, including when CR4.OSXSAVE is clear.
    match byte_size {
        4 => bytes.push(0xf3), // MOVSS
        8 => bytes.push(0xf2), // MOVSD
        16 => {}               // MOVUPS
        _ => {
            return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                byte_size,
            ));
        }
    }
    let rex = 0x40 | ((number >> 3) << 2) | (base >> 3);
    if rex != 0x40 {
        bytes.push(rex);
    }
    bytes.extend_from_slice(&[0x0f, if load { 0x10 } else { 0x11 }]);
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
) -> Result<Vec<u8>, X86_64FrameProtocolError> {
    let mut bytes = Vec::with_capacity(12);
    encode_memory_signed_into(model, view, base, displacement, byte_size, load, &mut bytes)?;
    Ok(bytes)
}

fn encode_memory_signed_into(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    base: u8,
    displacement: i32,
    byte_size: u8,
    load: bool,
    bytes: &mut Vec<u8>,
) -> Result<(), X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    bytes.clear();
    if matches!(byte_size, 32 | 64) {
        use crate::x86_64_encoding::packed_integer::{Instruction, ZmmLane};
        use target_x86_64::X86VectorBank;
        let bank = if byte_size == 32 {
            X86VectorBank::Ymm
        } else {
            X86VectorBank::Zmm
        };
        let vector = bank
            .encoding(model, view)
            .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
        let transfer = match (byte_size, load) {
            (32, true) if vector < 16 => Instruction::VmovdquYmmLoad {
                destination_ymm: vector,
                base,
                disp: displacement,
            },
            (32, false) if vector < 16 => Instruction::VmovdquYmmStore {
                source_ymm: vector,
                base,
                disp: displacement,
            },
            // High YMM views use the existing EVEX.VL VMOVDQU32 encoding.
            (32, true) => Instruction::VmovupsYmmLoad {
                destination_ymm: vector,
                base,
                disp: displacement,
            },
            (32, false) => Instruction::VmovupsYmmStore {
                source_ymm: vector,
                base,
                disp: displacement,
            },
            (64, true) => Instruction::LoadIntegerZmm {
                lane: ZmmLane::Qword,
                destination_zmm: vector,
                base,
                displacement,
            },
            (64, false) => Instruction::StoreIntegerZmm {
                lane: ZmmLane::Qword,
                source_zmm: vector,
                base,
                displacement,
            },
            _ => {
                return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                    byte_size,
                ));
            }
        };
        transfer
            .encode(bytes)
            .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
        return Ok(());
    }
    if let Some(number) = xmm_register_code(model, view)? {
        if number >= 16 {
            use crate::x86_64_encoding::packed_integer::Instruction;
            if byte_size != 16 {
                return Err(X86_64FrameProtocolError::UnsupportedTransferWidth(
                    byte_size,
                ));
            }
            let transfer = if load {
                Instruction::VmovdquLoad {
                    destination_xmm: number,
                    base,
                    disp: displacement,
                }
            } else {
                Instruction::VmovdquStore {
                    source_xmm: number,
                    base,
                    disp: displacement,
                }
            };
            transfer
                .encode(bytes)
                .ok_or(X86_64FrameProtocolError::UnknownOrUnsupportedView(view))?;
        } else {
            append_xmm_memory_signed(bytes, number, base, displacement, byte_size, load)?;
        }
        return Ok(());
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
    append_signed_memory_operand(bytes, register, base, displacement);
    Ok(())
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
    let mut bytes = Vec::with_capacity(8);
    encode_frame_address_signed_into(model, view, displacement, &mut bytes)?;
    Ok(bytes)
}

pub(crate) fn encode_frame_address_signed_into(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
    displacement: i32,
    bytes: &mut Vec<u8>,
) -> Result<(), X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    let register = register_code(model, view)?;
    bytes.clear();
    bytes.extend_from_slice(&[0x48 | ((register >> 3) << 2), 0x8d]);
    append_signed_memory_operand(bytes, register, 4, displacement);
    Ok(())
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
        .and_then(|value| i32::try_from(value).ok())
        .ok_or(X86_64FrameProtocolError::OffsetOutOfRange)?;
    let register = register_code(model, view)?;
    let mut bytes = Vec::with_capacity(if member_offset_bytes != 0 { 24 } else { 16 });
    // `lea r, [rsp + offset + (align - 1)]` then `and r, -align` rounds a
    // 16-byte-aligned stack slot up to any power-of-two alignment > 16.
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
