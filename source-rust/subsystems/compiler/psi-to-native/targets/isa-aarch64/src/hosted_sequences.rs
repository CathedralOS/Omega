/*
We encode and decode import-free hosted AArch64 syscall sequences for Linux
(`svc #0` with syscall number in `x8`) and Darwin (`svc #0x80` with syscall
number in `x16` and carry-flag error reporting), covering stack-home byte reads
and literal line writes.
*/

use diagnostics::Diagnostic;

pub(crate) fn read_byte_payload_address(payload_byte_offset: u32) -> Vec<u32> {
    crate::immediate_offset::address_words(1, 31, u64::from(payload_byte_offset))
}

fn read_byte_home_address(
    home_byte_offset: u32,
    payload_byte_offset: u32,
    host: &str,
) -> Result<Vec<u32>, Diagnostic> {
    if !home_byte_offset.is_multiple_of(4)
        || home_byte_offset.checked_add(4) != Some(payload_byte_offset)
    {
        return Err(Diagnostic::error(format!(
            "{host} AArch64 read-byte home is not a word-aligned tag and payload"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(read_byte_payload_address(payload_byte_offset))
}

pub fn encode_linux_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    let mut words = read_byte_home_address(home_byte_offset, payload_byte_offset, "Linux")?;
    words.push(0xb81f_c03f);
    words.push(0xb900_003f);
    words.push(u32::from_le_bytes(encode_movz(0, 0)));
    words.push(u32::from_le_bytes(encode_movz(2, 1)));
    words.push(u32::from_le_bytes(encode_movz(8, 63)));
    words.push(u32::from_le_bytes(encode_svc(0)));
    words.push(0xb400_0000 | (7 << 5));
    words.push(u32::from_le_bytes(encode_compare_x_immediate(0, 1)?));
    words.push(0x5400_0001 | (4 << 5));
    words.push(0x5280_0029);
    words.push(0xb81f_c029);
    words.push(0x1400_0002);
    words.push(u32::from_le_bytes(encode_brk(0)));
    Ok(words.into_iter().flat_map(u32::to_le_bytes).collect())
}

pub fn encode_macos_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    let address = read_byte_home_address(home_byte_offset, payload_byte_offset, "Darwin")?;
    let reach = u32::try_from(address.len()).expect("one or two address words");
    let mut words = address.clone();
    words.push(0xb81f_c03f);
    words.push(0xb900_003f);
    words.push(u32::from_le_bytes(encode_movz(0, 0)));
    words.push(u32::from_le_bytes(encode_movz(2, 1)));
    words.push(u32::from_le_bytes(encode_movz(16, 3)));
    words.push(u32::from_le_bytes(encode_svc(0x80)));
    words.push(0x5400_0002 | ((7 + reach) << 5));
    words.push(0xb400_0000 | ((7 + reach) << 5));
    words.push(u32::from_le_bytes(encode_compare_x_immediate(0, 1)?));
    words.push(0x5400_0001 | ((4 + reach) << 5));
    words.push(0x5280_0029);
    words.extend(address);
    words.push(0xb81f_c029);
    words.push(0x1400_0002);
    words.push(u32::from_le_bytes(encode_brk(0)));
    Ok(words.into_iter().flat_map(u32::to_le_bytes).collect())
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
    let mut bytes = Vec::new();
    let adr_offset = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    append_unsigned_immediate(&mut bytes, 2, payload_len);
    bytes.extend(encode_movz(8, 64));
    let loop_offset = bytes.len();
    bytes.extend(encode_movz(0, 1));
    bytes.extend(encode_svc(0));
    bytes.extend(encode_compare_x_immediate(0, 0)?);
    let trap_branch_offset = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend(encode_add_x_register(1, 1, 0));
    bytes.extend(encode_subs_x_register(2, 2, 0));
    let loop_branch_offset = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    let data_skip_offset = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    let trap_offset = bytes.len();
    bytes.extend(encode_brk(0));
    let data_offset = bytes.len();
    bytes.extend_from_slice(literal);
    bytes.push(b'\n');
    let data_end = bytes.len();
    while bytes.len() % 4 != 0 {
        bytes.push(0);
    }
    let after_data = bytes.len();

    let adr_distance = i32::try_from(data_offset as i128 - adr_offset as i128).map_err(|_| {
        Diagnostic::error("Linux AArch64 write_line ADR is out of range")
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
    })?;
    if !(-(1 << 20)..(1 << 20)).contains(&adr_distance) {
        return Err(
            Diagnostic::error("Linux AArch64 write_line ADR is out of range")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed),
        );
    }
    let immediate = adr_distance as u32 & 0x1f_ffff;
    let adr = 0x1000_0000 | ((immediate & 0x3) << 29) | (((immediate >> 2) & 0x7ffff) << 5) | 1;
    crate::codec_bytes::patch_encoded(&mut bytes, adr_offset, adr.to_le_bytes());
    bytes[trap_branch_offset..trap_branch_offset + 4].copy_from_slice(
        &encode_conditional_branch_less_or_equal(
            isize::try_from(trap_offset).unwrap() - isize::try_from(trap_branch_offset).unwrap(),
        )?,
    );
    bytes[loop_branch_offset..loop_branch_offset + 4].copy_from_slice(
        &encode_conditional_branch_not_equal(
            isize::try_from(loop_offset).unwrap() - isize::try_from(loop_branch_offset).unwrap(),
        )?,
    );
    bytes[data_skip_offset..data_skip_offset + 4].copy_from_slice(&encode_unconditional_branch(
        isize::try_from(after_data).unwrap() - isize::try_from(data_skip_offset).unwrap(),
    )?);
    Ok((bytes, data_offset..data_end))
}

fn instruction(word: u32) -> [u8; 4] {
    word.to_le_bytes()
}

fn encode_movz(register: u8, immediate: u16) -> [u8; 4] {
    instruction(0xD2800000 | (u32::from(immediate) << 5) | u32::from(register))
}

fn encode_movk(register: u8, immediate: u16, halfword_shift: u8) -> [u8; 4] {
    instruction(
        0xF2800000
            | (u32::from(halfword_shift) << 21)
            | (u32::from(immediate) << 5)
            | u32::from(register),
    )
}

fn append_unsigned_immediate(bytes: &mut Vec<u8>, register: u8, value: u64) {
    bytes.extend(encode_movz(register, halfword(value, 0)));
    for halfword_shift in 1..4 {
        let immediate = halfword(value, halfword_shift);
        if immediate != 0 {
            bytes.extend(encode_movk(register, immediate, halfword_shift));
        }
    }
}

fn halfword(value: u64, halfword_shift: u8) -> u16 {
    ((value >> (u64::from(halfword_shift) * 16)) & 0xffff) as u16
}

fn encode_svc(immediate: u16) -> [u8; 4] {
    instruction(0xD4000001 | (u32::from(immediate) << 5))
}

fn encode_brk(immediate: u16) -> [u8; 4] {
    instruction(0xD4200000 | (u32::from(immediate) << 5))
}

fn encode_compare_x_immediate(register: u8, value: u32) -> Result<[u8; 4], Diagnostic> {
    if value > 4095 {
        return Err(Diagnostic::error(format!(
            "AArch64 MVP encoder cannot compare value `{value}` yet"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(instruction(
        0xF100001F | (value << 10) | (u32::from(register) << 5),
    ))
}

fn encode_add_x_register(
    destination_register: u8,
    left_register: u8,
    right_register: u8,
) -> [u8; 4] {
    instruction(
        0x8B000000
            | (u32::from(right_register) << 16)
            | (u32::from(left_register) << 5)
            | u32::from(destination_register),
    )
}

fn encode_subs_x_register(
    destination_register: u8,
    left_register: u8,
    right_register: u8,
) -> [u8; 4] {
    instruction(
        0xEB000000
            | (u32::from(right_register) << 16)
            | (u32::from(left_register) << 5)
            | u32::from(destination_register),
    )
}

fn encode_conditional_branch_not_equal(byte_distance: isize) -> Result<[u8; 4], Diagnostic> {
    encode_conditional_branch(byte_distance, 0x1, "b.ne")
}

fn encode_conditional_branch_less_or_equal(byte_distance: isize) -> Result<[u8; 4], Diagnostic> {
    encode_conditional_branch(byte_distance, 0xd, "b.le")
}

fn encode_conditional_branch(
    byte_distance: isize,
    condition: u32,
    instruction_name: &str,
) -> Result<[u8; 4], Diagnostic> {
    let distance = checked_instruction_distance(byte_distance, 19, instruction_name)?;
    Ok(instruction(
        0x54000000 | ((distance as u32 & 0x7ffff) << 5) | condition,
    ))
}

fn encode_unconditional_branch(byte_distance: isize) -> Result<[u8; 4], Diagnostic> {
    let distance = checked_instruction_distance(byte_distance, 26, "b")?;
    Ok(instruction(0x14000000 | (distance as u32 & 0x03ff_ffff)))
}

fn checked_instruction_distance(
    byte_distance: isize,
    immediate_bits: u8,
    instruction_name: &str,
) -> Result<isize, Diagnostic> {
    if byte_distance % 4 != 0 {
        return Err(Diagnostic::error(format!(
            "AArch64 {instruction_name} target is not instruction aligned: {byte_distance} byte(s)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    let distance = byte_distance / 4;
    let min = -(1isize << (immediate_bits - 1));
    let max = (1isize << (immediate_bits - 1)) - 1;
    if distance < min || distance > max {
        return Err(Diagnostic::error(format!(
            "AArch64 {instruction_name} target is out of range: {distance} instruction(s)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(distance)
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
