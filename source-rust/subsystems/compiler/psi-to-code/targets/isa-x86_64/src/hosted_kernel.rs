// Encodes import-free hosted x86-64 `syscall` leaves for Linux and Intel macOS
// (re-exporting kernel syscall metadata and providing inline Linux write-line
// literal emission).

use diagnostics::Diagnostic;

pub(crate) use target_x86_64::hosted_kernel::*;

#[cfg(test)]
mod tests;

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
    // Retries short `SYS_write` returns until `rdx == 0`, traps on `<= 0`
    // (error or zero-progress write), then jumps over the inline literal + '\n'.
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
