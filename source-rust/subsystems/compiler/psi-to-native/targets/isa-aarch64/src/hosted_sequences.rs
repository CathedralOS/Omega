/*
We encode and decode import-free hosted AArch64 syscall sequences for Linux
(`svc #0` with syscall number in `x8`) and Darwin (`svc #0x80` with syscall
number in `x16` and carry-flag error reporting), covering stack-home byte reads
and literal line writes.
*/

use diagnostics::Diagnostic;

use crate::immediate_offset::{address_word_count, append_address_bytes};

fn validate_read_byte_home(
    home_byte_offset: u32,
    payload_byte_offset: u32,
    host: &str,
) -> Result<(), Diagnostic> {
    if !home_byte_offset.is_multiple_of(4)
        || home_byte_offset.checked_add(4) != Some(payload_byte_offset)
    {
        return Err(Diagnostic::error(format!(
            "{host} AArch64 read-byte home is not a word-aligned tag and payload"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(())
}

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

const LINUX_READ_BYTE_TAIL: [u32; 13] = [
    0xb81f_c03f,            // stur wzr, [x1, #-4]
    0xb900_003f,            // str wzr, [x1]
    word_movz(0, 0),        // movz x0, #0
    word_movz(2, 1),        // movz x2, #1
    word_movz(8, 63),       // movz x8, #63
    word_svc(0),            // svc #0
    0xb400_0000 | (7 << 5), // cbz x0, +7
    word_cmp_x_imm(0, 1),   // cmp x0, #1
    0x5400_0001 | (4 << 5), // b.ne +4
    0x5280_0029,            // movz w9, #1
    0xb81f_c029,            // stur w9, [x1, #-4]
    0x1400_0002,            // b +2
    word_brk(0),            // brk #0
];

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

pub fn encode_linux_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    validate_read_byte_home(home_byte_offset, payload_byte_offset, "Linux")?;
    let addr_words = address_word_count(u64::from(payload_byte_offset)) as usize;
    let mut bytes = Vec::with_capacity((addr_words + LINUX_READ_BYTE_TAIL.len()) * 4);
    append_address_bytes(&mut bytes, 1, 31, u64::from(payload_byte_offset));
    for word in LINUX_READ_BYTE_TAIL {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    Ok(bytes)
}

pub fn encode_macos_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    validate_read_byte_home(home_byte_offset, payload_byte_offset, "Darwin")?;
    let reach = address_word_count(u64::from(payload_byte_offset)) as u32;
    let mut bytes = Vec::with_capacity(((reach as usize) * 2 + 14) * 4);
    append_address_bytes(&mut bytes, 1, 31, u64::from(payload_byte_offset));
    let addr_byte_len = bytes.len();
    let mid_words = [
        0xb81f_c03f,
        0xb900_003f,
        word_movz(0, 0),
        word_movz(2, 1),
        word_movz(16, 3),
        word_svc(0x80),
        0x5400_0002 | ((7 + reach) << 5),
        0xb400_0000 | ((7 + reach) << 5),
        word_cmp_x_imm(0, 1),
        0x5400_0001 | ((4 + reach) << 5),
        0x5280_0029,
    ];
    for word in mid_words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.extend_from_within(..addr_byte_len);
    for word in [0xb81f_c029_u32, 0x1400_0002, word_brk(0)] {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    Ok(bytes)
}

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
    if payload_len >= (1 << 20) {
        return Err(Diagnostic::error(
            "Linux AArch64 write_line literal exceeds the PC-relative carrier",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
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
fn encode_brk(immediate: u16) -> [u8; 4] {
    word_brk(immediate).to_le_bytes()
}

#[cfg(test)]
mod tests {
    use super::{encode_brk, encode_linux_read_byte_to_stack, encode_linux_write_line_literal};

    #[test]
    fn linux_write_literal_and_read_byte_keep_exact_bytes() {
        let (bytes, data) = encode_linux_write_line_literal(&[0, 0x80, 0xff]).unwrap();
        assert_eq!(&bytes[data.clone()], &[0, 0x80, 0xff, b'\n']);
        assert_eq!(bytes.len() % 4, 0);
        assert_eq!(
            &bytes[data.start - 4..data.start],
            &0xd420_0000_u32.to_le_bytes()
        );

        let byte_read = encode_linux_read_byte_to_stack(16, 20).unwrap();
        assert_eq!(byte_read.len(), 14 * 4);
        assert_eq!(&byte_read[byte_read.len() - 4..], &encode_brk(0));
        assert!(encode_linux_read_byte_to_stack(2, 6).is_err());
    }
}
