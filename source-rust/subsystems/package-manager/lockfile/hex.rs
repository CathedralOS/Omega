// Shared lowercase-hex display wrapper (`Hex`) and 64-digit SHA-256 hex parser (`hex_digest`) for reports and lockfile text.

use std::fmt;

const LOWER_HEX: &[u8; 16] = b"0123456789abcdef";

pub(crate) struct Hex<'a, B: AsRef<[u8]> + ?Sized>(pub &'a B);

impl<B: AsRef<[u8]> + ?Sized> fmt::Display for Hex<'_, B> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut buffer = [0u8; 64];
        for chunk in self.0.as_ref().chunks(32) {
            for (index, &byte) in chunk.iter().enumerate() {
                buffer[index * 2] = LOWER_HEX[(byte >> 4) as usize];
                buffer[index * 2 + 1] = LOWER_HEX[(byte & 0x0f) as usize];
            }
            let text = std::str::from_utf8(&buffer[..chunk.len() * 2])
                .expect("lowercase ASCII hex digits are valid UTF-8");
            formatter.write_str(text)?;
        }
        Ok(())
    }
}

pub(crate) fn encode_hex_digest(digest: &[u8; 32]) -> [u8; 64] {
    let mut buffer = [0u8; 64];
    for (index, &byte) in digest.iter().enumerate() {
        buffer[index * 2] = LOWER_HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = LOWER_HEX[(byte & 0x0f) as usize];
    }
    buffer
}

#[inline]
fn lower_hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

pub(crate) fn hex_digest_bytes(bytes: &[u8]) -> Option<[u8; 32]> {
    if bytes.len() != 64 {
        return None;
    }
    let mut digest = [0u8; 32];
    let (pairs, _) = bytes.as_chunks::<2>();
    for (slot, &[hi, lo]) in digest.iter_mut().zip(pairs) {
        let high = lower_hex_nibble(hi)?;
        let low = lower_hex_nibble(lo)?;
        *slot = (high << 4) | low;
    }
    Some(digest)
}

pub(crate) fn hex_digest(text: &str) -> Option<[u8; 32]> {
    hex_digest_bytes(text.as_bytes())
}
