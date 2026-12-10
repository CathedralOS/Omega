/*
We encode and decode import-free hosted x86-64 `syscall` leaves for Linux and
Intel macOS (`encode_darwin_read_byte_to_stack`, `encode_linux_read_byte_to_stack`,
and `encode_linux_write_line_literal`), handling Darwin's `0x0200_0000` Unix
syscall class and carry-flag error reporting alongside Linux's negative-errno
contract.
*/

use diagnostics::Diagnostic;

pub(crate) use target_x86_64::hosted_kernel::*;

pub const LINUX_READ_BYTE_LEAF_BYTES: usize = 62;

pub const fn encode_darwin_read_byte_fixed(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> [u8; DARWIN_READ_BYTE_LEAF_BYTES] {
    let [h0, h1, h2, h3] = home_byte_offset.to_le_bytes();
    let [p0, p1, p2, p3] = payload_byte_offset.to_le_bytes();
    let [s0, s1, s2, s3] = DARWIN_READ.to_le_bytes();
    [
        0x31, 0xc0, // xor eax, eax
        0x89, 0x84, 0x24, h0, h1, h2, h3, // mov [rsp+home], eax
        0x89, 0x84, 0x24, p0, p1, p2, p3, // mov [rsp+payload], eax
        0x31, 0xff, // xor edi, edi
        0x48, 0x8d, 0xb4, 0x24, p0, p1, p2, p3, // lea rsi, [rsp+payload]
        0xba, 1, 0, 0, 0, // mov edx, 1
        0xb8, s0, s1, s2, s3, // mov eax, DARWIN_READ
        0x0f, 0x05, // syscall
        0x72, 25, // jc trap (+25 -> 65)
        0x48, 0x83, 0xf8, 0, // cmp rax, 0
        0x74, 21, // je done (+21 -> 67)
        0x48, 0x83, 0xf8, 1, // cmp rax, 1
        0x75, 13, // jne trap (+13 -> 65)
        0xc7, 0x84, 0x24, h0, h1, h2, h3, 1, 0, 0, 0, // mov dword [rsp+home], 1
        0xeb, 2, // jmp done (+2 -> 67)
        0x0f, 0x0b, // ud2
    ]
}

pub fn encode_darwin_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    Ok(encode_darwin_read_byte_fixed(home_byte_offset, payload_byte_offset).to_vec())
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

pub const fn encode_linux_read_byte_fixed(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> [u8; LINUX_READ_BYTE_LEAF_BYTES] {
    let [h0, h1, h2, h3] = home_byte_offset.to_le_bytes();
    let [p0, p1, p2, p3] = payload_byte_offset.to_le_bytes();
    [
        0x31, 0xc0, // xor eax, eax
        0x89, 0x84, 0x24, h0, h1, h2, h3, // mov [rsp+home], eax
        0x89, 0x84, 0x24, p0, p1, p2, p3, // mov [rsp+payload], eax
        0x31, 0xff, // xor edi, edi
        0x48, 0x8d, 0xb4, 0x24, p0, p1, p2, p3, // lea rsi, [rsp+payload]
        0xba, 1, 0, 0, 0, // mov edx, 1
        0x31, 0xc0, // xor eax, eax (SYS_read = 0)
        0x0f, 0x05, // syscall
        0x48, 0x83, 0xf8, 0, // cmp rax, 0
        0x74, 21, // je done (+21 -> 62)
        0x48, 0x83, 0xf8, 1, // cmp rax, 1
        0x75, 13, // jne trap (+13 -> 60)
        0xc7, 0x84, 0x24, h0, h1, h2, h3, 1, 0, 0, 0, // mov dword [rsp+home], 1
        0xeb, 2, // jmp done (+2 -> 62)
        0x0f, 0x0b, // ud2
    ]
}

pub fn encode_linux_read_byte_to_stack(
    home_byte_offset: u32,
    payload_byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    Ok(encode_linux_read_byte_fixed(home_byte_offset, payload_byte_offset).to_vec())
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
    let skip_rel = i32::try_from(u64::from(payload_len) + 2).map_err(|_| {
        Diagnostic::error("Linux x86-64 write_line branch is out of range")
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
    })?;
    let [l0, l1, l2, l3] = payload_len.to_le_bytes();
    let [k0, k1, k2, k3] = skip_rel.to_le_bytes();
    let mut bytes = Vec::with_capacity(52 + payload_len as usize);
    bytes.extend_from_slice(&[
        0xbf, 1, 0, 0, 0, // mov edi, 1
        0x48, 0x8d, 0x35, 40, 0, 0, 0, // lea rsi, [rip + 40] (-> 52)
        0xba, l0, l1, l2, l3, // mov edx, payload_len
        0xb8, 1, 0, 0, 0, // mov eax, 1 (SYS_write)
        0x0f, 0x05, // syscall
        0x48, 0x85, 0xc0, // test rax, rax
        0x0f, 0x8e, 17, 0, 0, 0, // jle trap (+17 -> 50)
        0x48, 0x01, 0xc6, // add rsi, rax
        0x48, 0x29, 0xc2, // sub rdx, rax
        0x0f, 0x85, 0xe4, 0xff, 0xff, 0xff, // jne loop (-28 -> 17)
        0xe9, k0, k1, k2, k3, // jmp done (+(payload_len + 2))
        0x0f, 0x0b, // ud2
    ]);
    let data_offset = bytes.len();
    bytes.extend_from_slice(literal);
    bytes.push(b'\n');
    let data_end = bytes.len();
    Ok((bytes, data_offset..data_end))
}

#[cfg(test)]
mod linux_tests;
