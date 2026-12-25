// Encodes and validates x86-64 SIB-indexed scalar loads and stores (`[base + index * scale + disp]`).

use super::*;

#[derive(Clone, Copy)]
struct IndexedRequest {
    access: selected_instructions::instructions::IndexedMemory,
    regs: [u8; 3], // Hardware GPR codes `[base, index, reg]`; `index` is never 4 (`rsp`).
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<IndexedRequest, Error> {
    guard_canonical(physical)?;
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    let access = kind.indexed_memory().ok_or(Error::EncodedFormMismatch)?;
    if disp != access.byte_offset
        || alternative
            != (MachineAlternativeKey {
                family: access.family,
                variant: 0,
            })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let mut regs = [0u8; 3];
    for (slot_index, &operand_id) in operands.iter().enumerate() {
        let code = resolve_gpr64_code(physical, operand_id)?;
        if slot_index < regs.len() {
            regs[slot_index] = code;
        }
    }
    if operands.len() != regs.len() {
        return Err(Error::EncodedFormMismatch);
    }
    // SIB index code 4 (`rsp`) means "no index register" in x86-64 encoding.
    if regs[1] == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(IndexedRequest { access, regs })
}

fn encode_bytes(req: IndexedRequest) -> ([u8; 11], usize) {
    let [base, index, reg] = req.regs;
    let mut buffer = [0u8; 11];
    let mut len = 0usize;
    let mut push = |byte: u8| {
        buffer[len] = byte;
        len += 1;
    };
    if req.access.is_store() {
        if req.access.byte_size == 2 {
            push(0x66);
        }
        let rex_b = rex(req.access.byte_size == 8, reg, index, base);
        if rex_b != 0x40 || (req.access.byte_size == 1 && reg >= 4) {
            push(rex_b);
        }
        push(if req.access.byte_size == 1 {
            0x88
        } else {
            0x89
        });
    } else if req.access.signed {
        push(rex(true, reg, index, base));
        match req.access.byte_size {
            1 => {
                push(0x0f);
                push(0xbe);
            }
            2 => {
                push(0x0f);
                push(0xbf);
            }
            4 => push(0x63),
            _ => unreachable!("validated non-8 signed width"),
        }
    } else {
        let rex_b = rex(req.access.byte_size == 8, reg, index, base);
        if rex_b != 0x40 {
            push(rex_b);
        }
        match req.access.byte_size {
            1 => {
                push(0x0f);
                push(0xb6);
            }
            2 => {
                push(0x0f);
                push(0xb7);
            }
            _ => push(0x8b),
        }
    }
    // `rbp`/`r13` (`base & 7 == 5`) cannot use `mod == 0` in SIB because that
    // encodes a disp32-only address with no base; promote to `mod == 1` (`disp8 = 0`).
    let mode = if req.access.byte_offset == 0 && base & 7 != 5 {
        0
    } else if i8::try_from(req.access.byte_offset).is_ok() {
        1
    } else {
        2
    };
    push(modrm(mode, reg, 4));
    push(((req.access.scale.trailing_zeros() as u8) << 6) | ((index & 7) << 3) | (base & 7));
    match mode {
        0 => {}
        1 => push(req.access.byte_offset as u8),
        _ => {
            for byte in req.access.byte_offset.to_le_bytes() {
                push(byte);
            }
        }
    }
    (buffer, len)
}

fn finish(
    req: IndexedRequest,
    operands: &[RegisterViewId],
    bytes: Vec<u8>,
) -> ValidatedX86_64SelectedFormEncoding {
    let (reads, writes, ext_reads, ext_writes, memory) = if req.access.is_store() {
        (
            vec![operands[0], operands[1], operands[2]],
            Vec::new(),
            vec![0, 1, 2],
            Vec::new(),
            MemEff::WriteIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
            },
        )
    } else {
        (
            vec![operands[0], operands[1]],
            vec![operands[2]],
            vec![0, 1],
            vec![2],
            MemEff::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count: u16::from(req.access.byte_size),
            },
        )
    };
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: reads,
            register_writes: writes,
            writes_rflags: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: ext_reads,
                external_operand_writes: ext_writes,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: Vec::new(),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: Trap::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let req = request(physical, kind, alternative, operands, displacement)?;
    let (buffer, len) = encode_bytes(req);
    Ok(finish(req, operands, buffer[..len].to_vec()))
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let req = request(physical, kind, alternative, operands, displacement)?;
    if bytes.is_empty() {
        return Err(Error::MalformedEncoding);
    }
    let (buffer, len) = encode_bytes(req);
    if bytes != &buffer[..len] {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(req, operands, bytes.to_vec()))
}
