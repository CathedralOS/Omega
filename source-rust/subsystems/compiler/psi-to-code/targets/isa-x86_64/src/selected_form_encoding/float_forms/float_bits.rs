// Encodes and validates baseline SSE2 bit transfers between XMM and GPR registers.

use super::*;

fn operands(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    values: &[RegisterViewId],
) -> Result<(u8, u8, bool, bool), Error> {
    guard_canonical(physical)?;
    let (family, to_bits, wide) =
        float_bit_transfer_properties(kind).ok_or(Error::AlternativeMismatch)?;
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    let &[source, destination] = values else {
        return Err(Error::OperandCountMismatch);
    };
    let (float, bits) = if to_bits {
        (source, destination)
    } else {
        (destination, source)
    };
    let float_register = target_x86_64::X86VectorBank::Xmm
        .encoding(physical, float)
        .filter(|&index| index < 16)
        .ok_or(Error::UnknownOrNonGpr64View(float))?;
    Ok((
        float_register,
        resolve_registers(physical, &[bits])?[0],
        to_bits,
        wide,
    ))
}

fn encode_bytes(float: u8, bits: u8, to_bits: bool, wide: bool) -> ([u8; 5], usize) {
    // MOVD and MOVQ are baseline SSE2. The post-allocation pass can still
    // promote these to VEX when it has an AVX guarantee for the block.
    let rex = 0x40 | (u8::from(wide) << 3) | ((float >> 3) << 2) | (bits >> 3);
    let opcode = if to_bits { 0x7e } else { 0x6e };
    let modrm = 0xc0 | ((float & 7) << 3) | (bits & 7);
    if rex == 0x40 {
        ([0x66, 0x0f, opcode, modrm, 0], 4)
    } else {
        ([0x66, rex, 0x0f, opcode, modrm], 5)
    }
}

fn finish(values: &[RegisterViewId], bytes: Vec<u8>) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: vec![values[0]],
            register_writes: vec![values[1]],
            writes_rflags: false,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]),
        },
    }
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    values: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (float, bits, to_bits, wide) = operands(physical, kind, alternative, values)?;
    let (buffer, len) = encode_bytes(float, bits, to_bits, wide);
    Ok(finish(values, buffer[..len].to_vec()))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    values: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (float, bits, to_bits, wide) = operands(physical, kind, alternative, values)?;
    let (buffer, len) = encode_bytes(float, bits, to_bits, wide);
    if bytes.first() != Some(&0x66) {
        return Err(Error::MalformedEncoding);
    }
    if bytes != &buffer[..len] {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(values, bytes.to_vec()))
}
