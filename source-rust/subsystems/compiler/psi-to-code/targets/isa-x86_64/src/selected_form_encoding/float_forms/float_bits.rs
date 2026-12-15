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
    let float_view = physical
        .model()
        .view(float)
        .ok_or(Error::UnknownOrNonGpr64View(float))?;
    let float_reg = float_view
        .name
        .strip_prefix("xmm")
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&n| n <= 15)
        .ok_or(Error::UnknownOrNonGpr64View(float))?;
    if float_view.bits != 128 || !float_view.allocatable {
        return Err(Error::UnknownOrNonGpr64View(float));
    }
    Ok((
        float_reg,
        resolve_registers(physical, &[bits])?[0],
        to_bits,
        wide,
    ))
}

fn encode_bytes(float: u8, bits: u8, to_bits: bool, wide: bool) -> ([u8; 5], usize) {
    // VEX.128.66.0F.{W0|W1} {6E|7E} /r: vmovd / vmovq (avoids AVX-SSE transition stalls).
    let r_bar = ((!(float >> 3)) & 1) << 7;
    let b_bar = ((!(bits >> 3)) & 1) << 5;
    let opcode = if to_bits { 0x7e } else { 0x6e };
    let modrm = 0xc0 | ((float & 7) << 3) | (bits & 7);
    if !wide && bits < 8 {
        ([0xc5, r_bar | 0x79, opcode, modrm, 0], 4)
    } else {
        (
            [
                0xc4,
                r_bar | 0x40 | b_bar | 0x01,
                (u8::from(wide) << 7) | 0x79,
                opcode,
                modrm,
            ],
            5,
        )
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
    let (buf, len) = encode_bytes(float, bits, to_bits, wide);
    Ok(finish(values, buf[..len].to_vec()))
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    values: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (float, bits, to_bits, wide) = operands(physical, kind, alternative, values)?;
    let (buf, len) = encode_bytes(float, bits, to_bits, wide);
    if bytes.is_empty() || (bytes[0] != 0xc4 && bytes[0] != 0xc5) {
        return Err(Error::MalformedEncoding);
    }
    if bytes != &buf[..len] {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(finish(values, bytes.to_vec()))
}
