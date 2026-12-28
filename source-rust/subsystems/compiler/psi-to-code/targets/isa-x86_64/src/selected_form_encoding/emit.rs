// Shared low-level x86-64 instruction-byte emitters and label-stream assembler for `selected_form_encoding`.

use super::X86_64SelectedFormEncodingError as Error;

pub const X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET: u16 = 3; // Offset of `disp32` inside 7-byte `lea reg, [rip + disp32]`.

pub(crate) const fn rex(wide: bool, register: u8, index: u8, base: u8) -> u8 {
    0x40 | (if wide { 8 } else { 0 }) | ((register >> 3) << 2) | ((index >> 3) << 1) | (base >> 3)
}

pub(crate) const fn rex64(register: u8, index: u8, base: u8) -> u8 {
    rex(true, register, index, base)
}

pub(crate) const fn modrm(mode: u8, register: u8, rm: u8) -> u8 {
    (mode << 6) | ((register & 7) << 3) | (rm & 7)
}

/// RBP and R13 need a displacement even at zero. RSP and R12 need a SIB byte.
pub(crate) fn append_base_displacement(bytes: &mut Vec<u8>, register: u8, base: u8, disp: i32) {
    let mode = if disp == 0 && base & 7 != 5 {
        0
    } else if i8::try_from(disp).is_ok() {
        1
    } else {
        2
    };
    bytes.push(modrm(mode, register, base));
    if base & 7 == 4 {
        bytes.push(0x24);
    }
    match mode {
        0 => {}
        1 => bytes.push(disp as u8),
        _ => bytes.extend(disp.to_le_bytes()),
    }
}

pub(crate) fn rr64(bytes: &mut Vec<u8>, opcode: u8, register: u8, rm: u8) {
    bytes.extend([rex64(register, 0, rm), opcode, modrm(3, register, rm)]);
}

// 32-bit `xor r32, r32` zero-extends into the full 64-bit GPR without needing REX.W.
pub(crate) fn append_self_clear(bytes: &mut Vec<u8>, register: u8) {
    let rex_byte = rex(false, register, 0, register);
    if rex_byte != 0x40 {
        bytes.push(rex_byte);
    }
    bytes.extend([0x31, modrm(3, register, register)]);
}

pub(crate) fn append_inc(bytes: &mut Vec<u8>, register: u8) {
    bytes.extend([rex64(0, 0, register), 0xff, modrm(3, 0, register)]);
}

pub(crate) fn append_self_test(bytes: &mut Vec<u8>, register: u8) {
    rr64(bytes, 0x85, register, register);
}

pub(crate) fn append_indexed_displacement(
    bytes: &mut Vec<u8>,
    register: u8,
    base: u8,
    index: u8,
    offset: u32,
) {
    let mode = if offset == 0 && base & 7 != 5 {
        0
    } else if offset <= 127 {
        1
    } else {
        2
    };
    bytes.push(modrm(mode, register, 4));
    bytes.push(((index & 7) << 3) | (base & 7));
    match mode {
        0 => {}
        1 => bytes.push(offset as u8),
        _ => bytes.extend(offset.to_le_bytes()),
    }
}

pub(crate) fn append_indexed_byte_load(
    bytes: &mut Vec<u8>,
    value: u8,
    base: u8,
    index: u8,
    offset: u32,
) {
    let rex_byte = rex(false, value, index, base);
    if rex_byte != 0x40 {
        bytes.push(rex_byte);
    }
    bytes.extend([0x0f, 0xb6]);
    append_indexed_displacement(bytes, value, base, index, offset);
}

// Emits `setcc r8; movzx r32, r8` to materialize a 0/1 boolean across the full 64-bit GPR.
// Registers 4..7 need an explicit REX (`0x40`) so the byte operand selects `spl`/`bpl`/`sil`/`dil`
// instead of the legacy high-byte registers `ah`/`ch`/`dh`/`bh`.
pub(crate) fn append_boolean(bytes: &mut Vec<u8>, destination: u8, condition: u8) {
    if destination >= 4 {
        bytes.push(0x40 | (destination >> 3));
    }
    bytes.extend([0x0f, 0x90 | condition, 0xc0 | (destination & 7)]);
    if destination >= 4 {
        bytes.push(0x40 | ((destination >> 3) << 2) | (destination >> 3));
    }
    bytes.extend([
        0x0f,
        0xb6,
        0xc0 | ((destination & 7) << 3) | (destination & 7),
    ]);
}

pub(crate) fn append_jcc_rel32<L>(
    bytes: &mut Vec<u8>,
    cc: u8,
    target: L,
    patches: &mut Vec<(usize, L)>,
) {
    bytes.extend([0x0f, cc]);
    patches.push((bytes.len(), target));
    bytes.extend([0; 4]);
}

pub(crate) fn append_jmp_rel32<L>(bytes: &mut Vec<u8>, target: L, patches: &mut Vec<(usize, L)>) {
    bytes.push(0xe9);
    patches.push((bytes.len(), target));
    bytes.extend([0; 4]);
}

pub(crate) fn assemble_labeled_stream<L: Copy + Eq, I: Copy>(
    stream: &[(Option<L>, I)],
    emit: impl Fn(&mut Vec<u8>, I, &mut Vec<(usize, L)>),
) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(stream.len() * 6);
    let mut labels: Vec<(L, usize)> = Vec::with_capacity(stream.len().min(8));
    let mut patches = Vec::with_capacity(stream.len().min(8));
    for &(label, insn) in stream {
        if let Some(label) = label {
            labels.push((label, bytes.len()));
        }
        emit(&mut bytes, insn, &mut patches);
    }
    for &(offset, target) in &patches {
        let Some(&(_, position)) = labels.iter().find(|&&(label, _)| label == target) else {
            return Err(Error::EncodedFormMismatch);
        };
        let rel = i32::try_from(position as i64 - (offset as i64 + 4))
            .map_err(|_| Error::MalformedEncoding)?;
        crate::codec_bytes::patch_encoded(&mut bytes, offset, rel.to_le_bytes());
    }
    Ok(bytes)
}

// Encodes `lea reg, [rip + 0]` with an unresolved 4-byte `disp32` at `X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET`.
pub(crate) const fn byte_literal_address_bytes(register: u8) -> [u8; 7] {
    [
        0x48 | ((register >> 3) << 2),
        0x8d,
        0x05 | ((register & 7) << 3),
        0,
        0,
        0,
        0,
    ]
}
