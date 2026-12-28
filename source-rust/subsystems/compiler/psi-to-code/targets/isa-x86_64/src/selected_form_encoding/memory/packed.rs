// Encodes and validates byte-by-byte 3-, 5-, 6-, and 7-byte packed memory
// loads and stores that have no single x86-64 integer instruction.

use super::*;
use register_model::RegisterUnitId;

fn canonical_condition_flags_units(
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<RegisterUnitId>, Error> {
    if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
        static CANONICAL_FLAGS_UNITS: std::sync::OnceLock<Vec<RegisterUnitId>> =
            std::sync::OnceLock::new();
        return Ok(CANONICAL_FLAGS_UNITS
            .get_or_init(|| {
                physical
                    .model()
                    .view_named("condition_flags")
                    .expect("canonical x86-64 condition_flags view")
                    .units
                    .clone()
            })
            .clone());
    }
    physical
        .model()
        .view_named("condition_flags")
        .map(|view| view.units.clone())
        .ok_or(Error::NonCanonicalPhysicalModel)
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<(bool, u8, u32, [u8; 3], X86_64SelectedFormFootprint), Error> {
    guard_canonical(physical)?;
    let disp = u32::try_from(displacement).map_err(|_| Error::EncodedFormMismatch)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (load, width, offset) = match kind {
        Kind::LoadPacked { byte_offset, width } => (true, width.byte_size(), byte_offset),
        Kind::StorePacked { byte_offset, width } => (false, width.byte_size(), byte_offset),
        _ => return Err(Error::EncodedFormMismatch),
    };
    let family = if load {
        match width {
            3 => Family::LoadPacked3,
            5 => Family::LoadPacked5,
            6 => Family::LoadPacked6,
            7 => Family::LoadPacked7,
            _ => return Err(Error::EncodedFormMismatch),
        }
    } else {
        Family::StorePacked
    };
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    if offset != disp
        || disp
            .checked_add(u32::from(width) - 1)
            .is_none_or(|end| end > i32::MAX as u32)
    {
        return Err(Error::EncodedFormMismatch);
    }
    let mut registers = [0u8; 3];
    for (slot_index, &operand_id) in operands.iter().enumerate() {
        let code = resolve_gpr64_code(physical, operand_id)?;
        if slot_index < registers.len() {
            registers[slot_index] = code;
        }
    }
    if operands.len() != registers.len() {
        return Err(Error::OperandCountMismatch);
    }
    if registers[2] == registers[0]
        || registers[2] == registers[1]
        || (load && registers[0] == registers[1])
    {
        return Err(Error::EncodedFormMismatch);
    }
    let reads = if load { vec![0u16] } else { vec![0, 1] };
    let writes = if load { vec![1u16, 2] } else { vec![2] };
    let implicit_unit_clobbers = canonical_condition_flags_units(physical)?;
    let footprint = X86_64SelectedFormFootprint {
        register_reads: reads
            .iter()
            .map(|&operand_index| operands[operand_index as usize])
            .collect(),
        register_writes: writes
            .iter()
            .map(|&operand_index| operands[operand_index as usize])
            .collect(),
        writes_rflags: true,
        encoded: MachineEncodedEffects {
            external_operand_reads: reads,
            external_operand_writes: writes,
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers,
            memory: if load {
                MemEff::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: u16::from(width),
                }
            } else {
                MemEff::WritePointerV1 { pointer_operand: 0 }
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: Trap::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
    };
    Ok((load, width, disp, registers, footprint))
}

// Emits a little-endian byte-by-byte sequence: loads zero-extend each byte into
// `scratch`, shift left by `i * 8`, and OR into `value`; stores copy `value`
// into `scratch` first so the caller's source register stays intact while we
// shift right by 8 after each byte store.
fn encode_bytes(load: bool, width: u8, disp: u32, [base, value, scratch]: [u8; 3]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(usize::from(width) * 16 + 3);
    if !load {
        rr64(&mut bytes, 0x89, value, scratch);
    }
    for byte_index in 0..width {
        let reg = if load && byte_index == 0 {
            value
        } else {
            scratch
        };
        bytes.push(rex(load, reg, 0, base));
        if load {
            bytes.push(0x0f);
        }
        bytes.extend([if load { 0xb6 } else { 0x88 }, modrm(2, reg, base)]);
        // `rsp`/`r12` (`base & 7 == 4`) requires a no-index SIB byte (`0x24`).
        if base & 7 == 4 {
            bytes.push(0x24);
        }
        bytes.extend((disp + u32::from(byte_index)).to_le_bytes());
        if load && byte_index != 0 {
            bytes.extend([
                rex64(0, 0, scratch),
                0xc1,
                modrm(3, 4, scratch),
                byte_index * 8,
            ]);
            rr64(&mut bytes, 0x09, scratch, value);
        } else if !load && byte_index + 1 != width {
            bytes.extend([rex64(0, 0, scratch), 0xc1, modrm(3, 5, scratch), 8]);
        }
    }
    bytes
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (load, width, disp, regs, footprint) =
        request(physical, kind, alternative, operands, displacement)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: encode_bytes(load, width, disp, regs),
        footprint,
    })
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (load, width, disp, regs, footprint) =
        request(physical, kind, alternative, operands, displacement)?;
    let expected = encode_bytes(load, width, disp, regs);
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: expected,
        footprint,
    })
}
