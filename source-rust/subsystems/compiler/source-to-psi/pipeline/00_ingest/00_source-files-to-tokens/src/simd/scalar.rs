// Scalar reference oracle for Stage 00 SIMD chunk classification tests.

use super::{COMPACT_SHUFFLE_LUT, POPCNT_LUT, SolChunkMasks};

#[inline]
pub(crate) fn classify_chunk64_sol(chunk: &[u8; 64]) -> SolChunkMasks {
    let mut ws = 0u64;
    let mut ident_cont = 0u64;
    let mut maybe_multi = 0u64;
    let mut colon = 0u64;
    let mut has_complex = false;
    let mut has_digit = false;
    for (byte_index, &byte) in chunk.iter().enumerate() {
        let bit = 1u64 << byte_index;
        match byte {
            b' ' | b'\t' | b'\r' | b'\n' => ws |= bit,
            b'0'..=b'9' => {
                ident_cont |= bit;
                has_digit = true;
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => ident_cont |= bit,
            b'(' | b')' | b',' | b';' | b'{' | b'}' | b'[' | b']' | b'@' | b'$' | b'^' | b'~'
            | b'?' | b'\\' | b'\'' => {}
            b':' => colon |= bit,
            b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.' => {
                maybe_multi |= bit
            }
            _ => has_complex = true,
        }
    }
    SolChunkMasks {
        ws,
        ident_cont,
        maybe_multi,
        colon,
        has_complex,
        has_digit,
    }
}

#[allow(dead_code)]
#[inline]
pub(crate) fn complex_mask64(chunk: &[u8; 64]) -> u64 {
    let mut mask = 0u64;
    for (byte_index, &byte) in chunk.iter().enumerate() {
        match byte {
            b' '
            | b'\t'
            | b'\r'
            | b'\n'
            | b'0'..=b'9'
            | b'a'..=b'z'
            | b'A'..=b'Z'
            | b'_'
            | b'('
            | b')'
            | b','
            | b';'
            | b'{'
            | b'}'
            | b'['
            | b']'
            | b'@'
            | b'$'
            | b'^'
            | b'~'
            | b'?'
            | b'\\'
            | b'\''
            | b':'
            | b'&'
            | b'='
            | b'!'
            | b'>'
            | b'|'
            | b'+'
            | b'-'
            | b'*'
            | b'%'
            | b'<'
            | b'.' => {}
            _ => mask |= 1u64 << byte_index,
        }
    }
    mask
}

#[allow(dead_code)]
#[inline(always)]
pub(crate) unsafe fn compact_mask64_raw(mask: u64, chunk_base: u32, mut out: *mut u32) -> usize {
    unsafe {
        let start = out;
        let bytes = mask.to_le_bytes();
        for (group, &mask_byte) in bytes.iter().enumerate() {
            let bit_count = *POPCNT_LUT.get_unchecked(mask_byte as usize) as usize;
            let offsets = COMPACT_SHUFFLE_LUT.0.get_unchecked(mask_byte as usize);
            let base = chunk_base.wrapping_add((group as u32) * 8);
            for &bit_offset in offsets.iter().take(bit_count) {
                *out = base.wrapping_add(bit_offset as u32);
                out = out.add(1);
            }
        }
        out.offset_from(start) as usize
    }
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
)))]
#[inline]
pub(super) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    bytes.iter().position(|&byte| byte == needle)
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
)))]
#[inline]
pub(super) fn find_byte2(first_byte: u8, second_byte: u8, bytes: &[u8]) -> Option<usize> {
    bytes
        .iter()
        .position(|&byte| byte == first_byte || byte == second_byte)
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
)))]
#[inline]
pub(super) fn find_byte4(
    first_byte: u8,
    second_byte: u8,
    third_byte: u8,
    fourth_byte: u8,
    bytes: &[u8],
) -> Option<usize> {
    bytes.iter().position(|&byte| {
        byte == first_byte || byte == second_byte || byte == third_byte || byte == fourth_byte
    })
}
