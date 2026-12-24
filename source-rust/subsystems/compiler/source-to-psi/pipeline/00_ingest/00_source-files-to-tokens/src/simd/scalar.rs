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
    for (i, &b) in chunk.iter().enumerate() {
        let bit = 1u64 << i;
        match b {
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
    for (i, &b) in chunk.iter().enumerate() {
        match b {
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
            _ => mask |= 1u64 << i,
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
        for (group, &b) in bytes.iter().enumerate() {
            let cnt = *POPCNT_LUT.get_unchecked(b as usize) as usize;
            let offsets = COMPACT_SHUFFLE_LUT.0.get_unchecked(b as usize);
            let base = chunk_base.wrapping_add((group as u32) * 8);
            for &off in offsets.iter().take(cnt) {
                *out = base.wrapping_add(off as u32);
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
    bytes.iter().position(|&b| b == needle)
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
)))]
#[inline]
pub(super) fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
    bytes.iter().position(|&byte| byte == a || byte == b)
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
)))]
#[inline]
pub(super) fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
    bytes
        .iter()
        .position(|&byte| byte == a || byte == b || byte == c || byte == d)
}
