// Encodes and validates x86-64 SIB-indexed scalar loads and stores (`[base + index * scale + disp]`).

use super::*;

#[derive(Clone, Copy)]
struct IndexedRequest {
    is_store: bool,
    signed: bool, // Only valid for 1-, 2-, or 4-byte loads (8-byte loads need no sign extension).
    width: u16,   // Access width in bytes: 1, 2, 4, or 8.
    scale: u8,    // SIB scale factor: 1, 2, 4, or 8.
    disp: i32,    // Signed byte displacement matching `byte_offset`.
    use_scaled_mem_effect: bool, // True for legacy `Load{16,32,64}Indexed` forms that report `ReadScaledIndexV1`.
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
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, is_store, signed, width, scale, expected_disp, use_scaled_mem_effect) = match kind
    {
        Kind::Load8Indexed => (Family::Load8Indexed, false, false, 1u16, 1u8, 0i32, false),
        Kind::Load16Indexed => (Family::Load16Indexed, false, false, 2, 2, 0, true),
        Kind::Load32Indexed => (Family::Load32Indexed, false, false, 4, 4, 0, true),
        Kind::Load64Indexed => (Family::Load64Indexed, false, false, 8, 8, 0, true),
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            signed,
        } if matches!(byte_size, 1 | 2 | 4 | 8)
            && (!signed || byte_size != 8)
            && matches!(scale, 1 | 2 | 4 | 8) =>
        {
            let family = match byte_size {
                1 => Family::LoadIndexed8,
                2 => Family::LoadIndexed16,
                4 => Family::LoadIndexed32,
                _ => Family::LoadIndexed64,
            };
            (
                family,
                false,
                signed,
                u16::from(byte_size),
                scale,
                byte_offset,
                false,
            )
        }
        Kind::StoreIndexed {
            byte_offset,
            byte_size,
            scale,
        } if matches!(byte_size, 1 | 2 | 4 | 8) && matches!(scale, 1 | 2 | 4 | 8) => (
            Family::StoreIndexed,
            true,
            false,
            u16::from(byte_size),
            scale,
            byte_offset,
            false,
        ),
        _ => return Err(Error::EncodedFormMismatch),
    };
    if disp != expected_disp || alternative != (MachineAlternativeKey { family, variant: 0 }) {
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
    Ok(IndexedRequest {
        is_store,
        signed,
        width,
        scale,
        disp,
        use_scaled_mem_effect,
        regs,
    })
}

fn encode_bytes(req: IndexedRequest) -> ([u8; 11], usize) {
    let [base, index, reg] = req.regs;
    let mut buf = [0u8; 11];
    let mut len = 0usize;
    let mut push = |b: u8| {
        buf[len] = b;
        len += 1;
    };
    if req.is_store {
        if req.width == 2 {
            push(0x66);
        }
        let rex_b = rex(req.width == 8, reg, index, base);
        if rex_b != 0x40 || (req.width == 1 && reg >= 4) {
            push(rex_b);
        }
        push(if req.width == 1 { 0x88 } else { 0x89 });
    } else if req.signed {
        push(rex(true, reg, index, base));
        match req.width {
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
        let rex_b = rex(req.width == 8, reg, index, base);
        if rex_b != 0x40 {
            push(rex_b);
        }
        match req.width {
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
    let mode = if req.disp == 0 && base & 7 != 5 {
        0
    } else if i8::try_from(req.disp).is_ok() {
        1
    } else {
        2
    };
    push(modrm(mode, reg, 4));
    push(((req.scale.trailing_zeros() as u8) << 6) | ((index & 7) << 3) | (base & 7));
    match mode {
        0 => {}
        1 => push(req.disp as u8),
        _ => {
            for b in req.disp.to_le_bytes() {
                push(b);
            }
        }
    }
    (buf, len)
}

fn finish(
    req: IndexedRequest,
    operands: &[RegisterViewId],
    bytes: Vec<u8>,
) -> ValidatedX86_64SelectedFormEncoding {
    let (reads, writes, ext_reads, ext_writes, memory) = if req.is_store {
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
            if req.use_scaled_mem_effect {
                MemEff::ReadScaledIndexV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    element_bytes: req.width,
                }
            } else {
                MemEff::ReadIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    byte_count: req.width,
                }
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
    let (buf, len) = encode_bytes(req);
    Ok(finish(req, operands, buf[..len].to_vec()))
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
    let (buf, len) = encode_bytes(req);
    if bytes != &buf[..len] {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(req, operands, bytes.to_vec()))
}
