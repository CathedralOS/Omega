/*
We encode and decode import-free hosted x86-64 `syscall` leaves for Linux and
Intel macOS (`encode_darwin_read_byte_to_stack`, `encode_linux_read_byte_to_stack`,
and `encode_linux_write_line_literal`), handling Darwin's `0x0200_0000` Unix
syscall class and carry-flag error reporting alongside Linux's negative-errno
contract.
*/

use diagnostics::Diagnostic;

pub(crate) use target_x86_64::hosted_kernel::*;

pub fn encode_darwin_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    let mut bytes = Vec::with_capacity(DARWIN_READ_BYTE_LEAF_BYTES);
    bytes.extend_from_slice(&[0x31, 0xc0]);
    for offset in [home_byte_offset, payload_byte_offset] {
        bytes.extend_from_slice(&[0x89, 0x84, 0x24]);
        crate::codec_bytes::push_encoded(&mut bytes, offset.to_le_bytes());
    }
    bytes.extend_from_slice(&[0x31, 0xff]);
    bytes.extend_from_slice(&[0x48, 0x8d, 0xb4, 0x24]);
    crate::codec_bytes::push_encoded(&mut bytes, payload_byte_offset.to_le_bytes());
    bytes.extend_from_slice(&[0xba, 1, 0, 0, 0]);
    bytes.push(0xb8);
    crate::codec_bytes::push_encoded(&mut bytes, DARWIN_READ.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x05]);
    let carry_branch = bytes.len();
    bytes.extend_from_slice(&[0x72, 0]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xf8, 0]);
    let eof_branch = bytes.len();
    bytes.extend_from_slice(&[0x74, 0]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xf8, 1]);
    let count_branch = bytes.len();
    bytes.extend_from_slice(&[0x75, 0]);
    bytes.extend_from_slice(&[0xc7, 0x84, 0x24]);
    crate::codec_bytes::push_encoded(&mut bytes, home_byte_offset.to_le_bytes());
    crate::codec_bytes::push_encoded(&mut bytes, 1_u32.to_le_bytes());
    let done_branch = bytes.len();
    bytes.extend_from_slice(&[0xeb, 0]);
    let trap = bytes.len();
    bytes.extend_from_slice(&[0x0f, 0x0b]);
    let done = bytes.len();

    let rel8 = |target: usize, end: usize| {
        i8::try_from(target as i128 - end as i128)
            .map(|value| value as u8)
            .map_err(|_| {
                Diagnostic::error("Darwin x86-64 read-byte branch is out of range")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
            })
    };
    bytes[carry_branch + 1] = rel8(trap, carry_branch + 2)?;
    bytes[eof_branch + 1] = rel8(done, eof_branch + 2)?;
    bytes[count_branch + 1] = rel8(trap, count_branch + 2)?;
    bytes[done_branch + 1] = rel8(done, done_branch + 2)?;
    Ok(bytes)
}

#[cfg(test)]
fn decode_darwin_read_byte(bytes: &[u8]) -> Option<u32> {
    target_x86_64::inspection::decode_x86_64_selected_hosted_read_byte(
        target::NativeTarget::macos_x64(),
        bytes,
    )
}

#[cfg(test)]
mod tests;

pub fn encode_linux_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    let mut bytes = Vec::with_capacity(72);
    bytes.extend_from_slice(&[0x31, 0xc0]);
    for offset in [home_byte_offset, payload_byte_offset] {
        bytes.extend_from_slice(&[0x89, 0x84, 0x24]);
        crate::codec_bytes::push_encoded(&mut bytes, offset.to_le_bytes());
    }
    bytes.extend_from_slice(&[0x31, 0xff]);
    bytes.extend_from_slice(&[0x48, 0x8d, 0xb4, 0x24]);
    crate::codec_bytes::push_encoded(&mut bytes, payload_byte_offset.to_le_bytes());
    bytes.extend_from_slice(&[0xba, 1, 0, 0, 0]);
    bytes.extend_from_slice(&[0x31, 0xc0]);
    bytes.extend_from_slice(&[0x0f, 0x05]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xf8, 0]);
    let eof_branch = bytes.len();
    bytes.extend_from_slice(&[0x74, 0]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xf8, 1]);
    let trap_branch = bytes.len();
    bytes.extend_from_slice(&[0x75, 0]);
    bytes.extend_from_slice(&[0xc7, 0x84, 0x24]);
    crate::codec_bytes::push_encoded(&mut bytes, home_byte_offset.to_le_bytes());
    crate::codec_bytes::push_encoded(&mut bytes, 1_u32.to_le_bytes());
    let done_branch = bytes.len();
    bytes.extend_from_slice(&[0xeb, 0]);
    let trap = bytes.len();
    bytes.extend_from_slice(&[0x0f, 0x0b]);
    let done = bytes.len();

    let rel8 = |target: usize, end: usize| {
        i8::try_from(target as i128 - end as i128)
            .map(|value| value as u8)
            .map_err(|_| {
                Diagnostic::error("Linux x86-64 read-byte branch is out of range")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
            })
    };
    bytes[eof_branch + 1] = rel8(done, eof_branch + 2)?;
    bytes[trap_branch + 1] = rel8(trap, trap_branch + 2)?;
    bytes[done_branch + 1] = rel8(done, done_branch + 2)?;
    Ok(bytes)
}

pub fn encode_linux_write_line_literal(
    literal: &[u8],
) -> Result<(Vec<u8>, std::ops::Range<usize>), Diagnostic> {
    let payload_len = literal
        .len()
        .checked_add(1)
        .and_then(|len| u32::try_from(len).ok())
        .ok_or_else(|| {
            Diagnostic::error("Linux x86-64 write_line literal is too large")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
        })?;
    let mut bytes = Vec::with_capacity(52 + payload_len as usize);
    bytes.extend_from_slice(&[0xbf, 1, 0, 0, 0]);
    let lea_offset = bytes.len();
    bytes.extend_from_slice(&[0x48, 0x8d, 0x35, 0, 0, 0, 0]);
    bytes.push(0xba);
    crate::codec_bytes::push_encoded(&mut bytes, payload_len.to_le_bytes());
    let loop_offset = bytes.len();
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0]);
    bytes.extend_from_slice(&[0x0f, 0x05]);
    bytes.extend_from_slice(&[0x48, 0x85, 0xc0]);
    let trap_branch_offset = bytes.len();
    bytes.extend_from_slice(&[0x0f, 0x8e, 0, 0, 0, 0]);
    bytes.extend_from_slice(&[0x48, 0x01, 0xc6]);
    bytes.extend_from_slice(&[0x48, 0x29, 0xc2]);
    let loop_branch_offset = bytes.len();
    bytes.extend_from_slice(&[0x0f, 0x85, 0, 0, 0, 0]);
    let data_skip_offset = bytes.len();
    bytes.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
    let trap_offset = bytes.len();
    bytes.extend_from_slice(&[0x0f, 0x0b]);
    let data_offset = bytes.len();
    bytes.extend_from_slice(literal);
    bytes.push(b'\n');
    let data_end = bytes.len();

    let relative = |target: usize, instruction_end: usize| -> Result<[u8; 4], Diagnostic> {
        i32::try_from(target as i128 - instruction_end as i128)
            .map(i32::to_le_bytes)
            .map_err(|_| {
                Diagnostic::error("Linux x86-64 write_line branch is out of range")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
            })
    };
    bytes[lea_offset + 3..lea_offset + 7].copy_from_slice(&relative(data_offset, lea_offset + 7)?);
    bytes[trap_branch_offset + 2..trap_branch_offset + 6]
        .copy_from_slice(&relative(trap_offset, trap_branch_offset + 6)?);
    bytes[loop_branch_offset + 2..loop_branch_offset + 6]
        .copy_from_slice(&relative(loop_offset, loop_branch_offset + 6)?);
    bytes[data_skip_offset + 1..data_skip_offset + 5]
        .copy_from_slice(&relative(data_end, data_skip_offset + 5)?);
    Ok((bytes, data_offset..data_end))
}

#[cfg(test)]
mod linux_tests;
