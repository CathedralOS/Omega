// Import-free Linux AArch64 syscall sequence for writing a literal line to
// stdout via `svc #0` with the payload embedded inline after the loop.

use diagnostics::Diagnostic;

const fn word_movz(register: u8, immediate: u16) -> u32 {
    0xD280_0000 | ((immediate as u32) << 5) | (register as u32)
}

const fn word_movk(register: u8, immediate: u16, halfword_shift: u8) -> u32 {
    0xF280_0000 | ((halfword_shift as u32) << 21) | ((immediate as u32) << 5) | (register as u32)
}

const fn word_svc(immediate: u16) -> u32 {
    0xD400_0001 | ((immediate as u32) << 5)
}

const fn word_brk(immediate: u16) -> u32 {
    0xD420_0000 | ((immediate as u32) << 5)
}

const fn word_cmp_x_imm(register: u8, value: u32) -> u32 {
    0xF100_001F | (value << 10) | ((register as u32) << 5)
}

const LINUX_WRITE_LINE_LOOP_WORDS: [u32; 8] = [
    word_movz(8, 64),     // movz x8, #64
    word_movz(0, 1),      // movz x0, #1
    word_svc(0),          // svc #0
    word_cmp_x_imm(0, 0), // cmp x0, #0
    0x5400_00ad,          // b.le +5 (trap)
    0x8b00_0021,          // add x1, x1, x0
    0xeb00_0042,          // subs x2, x2, x0
    0x54ff_ff41,          // b.ne -6 (loop)
];

pub fn encode_linux_write_line_literal(
    literal: &[u8],
) -> Result<(Vec<u8>, std::ops::Range<usize>), Diagnostic> {
    let payload_len = literal
        .len()
        .checked_add(1)
        .and_then(|len| u64::try_from(len).ok())
        .ok_or_else(|| {
            Diagnostic::error("Linux AArch64 write_line literal is too large")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
        })?;
    // `adr` has a signed 21-bit PC-relative range (±1 MiB), so capping the
    // payload below 1 MiB guarantees both `adr x1` and the forward skip branch
    // over the inline payload stay in range.
    if payload_len >= (1 << 20) {
        return Err(Diagnostic::error(
            "Linux AArch64 write_line literal exceeds the PC-relative carrier",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    // Layout: `adr x1` (4B) + `movz x2` (4B) + optional `movk x2` (4B) +
    // 8-word write loop (32B) + `b after_data` (4B) + `brk #0` (4B) + literal
    // + `\n` + zero padding to a 4-byte instruction boundary.
    let wide_len = payload_len > 0xffff;
    let data_offset: usize = if wide_len { 52 } else { 48 };
    let data_end = data_offset + payload_len as usize;
    let pad = (4 - (data_end & 3)) & 3;
    let after_data = data_end + pad;
    let skip_offset = data_offset - 8;
    let skip_words = ((after_data - skip_offset) / 4) as u32;
    let adr_imm = data_offset as u32;
    let adr = 0x1000_0000 | ((adr_imm & 0x3) << 29) | (((adr_imm >> 2) & 0x7ffff) << 5) | 1;

    let mut bytes = Vec::with_capacity(after_data);
    bytes.extend_from_slice(&adr.to_le_bytes());
    bytes.extend_from_slice(&word_movz(2, (payload_len & 0xffff) as u16).to_le_bytes());
    if wide_len {
        bytes.extend_from_slice(
            &word_movk(2, ((payload_len >> 16) & 0xffff) as u16, 1).to_le_bytes(),
        );
    }
    for word in LINUX_WRITE_LINE_LOOP_WORDS {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.extend_from_slice(&(0x1400_0000 | (skip_words & 0x03ff_ffff)).to_le_bytes());
    bytes.extend_from_slice(&word_brk(0).to_le_bytes());
    bytes.extend_from_slice(literal);
    bytes.push(b'\n');
    bytes.resize(after_data, 0);
    Ok((bytes, data_offset..data_end))
}

#[cfg(test)]
mod tests {
    use super::encode_linux_write_line_literal;

    #[test]
    fn linux_write_literal_keeps_exact_bytes() {
        let (bytes, data) = encode_linux_write_line_literal(&[0, 0x80, 0xff]).unwrap();
        assert_eq!(&bytes[data.clone()], &[0, 0x80, 0xff, b'\n']);
        assert_eq!(bytes.len() % 4, 0);
        assert_eq!(
            &bytes[data.start - 4..data.start],
            &0xd420_0000_u32.to_le_bytes()
        );
    }
}
