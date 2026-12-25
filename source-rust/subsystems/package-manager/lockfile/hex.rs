// We provide the lowercase-hex display wrapper (`Hex`) and strict lowercase
// SHA-256 hex encoders/decoders shared by reports and lockfile text.

use std::fmt;

const LOWER_HEX: &[u8; 16] = b"0123456789abcdef";

// Sentinel `0xff` marks invalid bytes (including uppercase hex) so
// `(high | low) & 0xf0 != 0` validates a whole nibble pair in one branch.
const LOWER_HEX_NIBBLE: [u8; 256] = {
    let mut table = [0xffu8; 256];
    let mut digit = 0usize;
    while digit < 10 {
        table[(b'0' as usize) + digit] = digit as u8;
        digit += 1;
    }
    let mut alpha = 0usize;
    while alpha < 6 {
        table[(b'a' as usize) + alpha] = (alpha + 10) as u8;
        alpha += 1;
    }
    table
};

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

#[inline]
pub(crate) fn encode_hex_digest(digest: &[u8; 32]) -> [u8; 64] {
    let mut buffer = [0u8; 64];
    for (index, &byte) in digest.iter().enumerate() {
        buffer[index * 2] = LOWER_HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = LOWER_HEX[(byte & 0x0f) as usize];
    }
    buffer
}

#[inline]
pub(crate) fn hex_digest_bytes(bytes: &[u8]) -> Option<[u8; 32]> {
    if bytes.len() != 64 {
        return None;
    }
    let mut digest = [0u8; 32];
    let (pairs, _) = bytes.as_chunks::<2>();
    for (slot, &[high_byte, low_byte]) in digest.iter_mut().zip(pairs) {
        let high = LOWER_HEX_NIBBLE[high_byte as usize];
        let low = LOWER_HEX_NIBBLE[low_byte as usize];
        if (high | low) & 0xf0 != 0 {
            return None;
        }
        *slot = (high << 4) | low;
    }
    Some(digest)
}

#[inline]
pub(crate) fn hex_digest(text: &str) -> Option<[u8; 32]> {
    hex_digest_bytes(text.as_bytes())
}

#[inline]
pub(crate) fn is_lower_hex(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .all(|&byte| LOWER_HEX_NIBBLE[byte as usize] & 0xf0 == 0)
}

#[inline]
pub(crate) fn decode_lower_hex_into(bytes: &[u8], output: &mut Vec<u8>) -> bool {
    if !bytes.len().is_multiple_of(2) {
        return false;
    }
    let (pairs, _) = bytes.as_chunks::<2>();
    for &[hi, lo] in pairs {
        let high = LOWER_HEX_NIBBLE[hi as usize];
        let low = LOWER_HEX_NIBBLE[lo as usize];
        if (high | low) & 0xf0 != 0 {
            return false;
        }
        output.push((high << 4) | low);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hex_digest_roundtrips_all_byte_values_and_rejects_uppercase_or_bad_lengths() {
        for base in (0u16..256).step_by(32) {
            let mut digest = [0u8; 32];
            for (offset, slot) in digest.iter_mut().enumerate() {
                *slot = (base + offset as u16) as u8;
            }
            let encoded = encode_hex_digest(&digest);
            let formatted = format!("{}", Hex(&digest));
            assert_eq!(formatted.as_bytes(), &encoded);
            assert_eq!(hex_digest(&formatted), Some(digest));
            assert_eq!(hex_digest(&formatted.to_ascii_uppercase()), None);
        }
        assert_eq!(hex_digest(&"a".repeat(63)), None);
        assert_eq!(hex_digest(&"a".repeat(65)), None);
        assert_eq!(hex_digest(&format!("{}g", "0".repeat(63))), None);

        let all_bytes: Vec<u8> = (0u8..=255u8).collect();
        let encoded_all = format!("{}", Hex(&all_bytes));
        assert!(is_lower_hex(encoded_all.as_bytes()));
        let mut decoded_all = Vec::with_capacity(all_bytes.len());
        assert!(decode_lower_hex_into(
            encoded_all.as_bytes(),
            &mut decoded_all
        ));
        assert_eq!(decoded_all, all_bytes);

        let mut scratch = Vec::new();
        assert!(!decode_lower_hex_into(b"0a1", &mut scratch));
        assert!(!decode_lower_hex_into(b"0a1Gff", &mut scratch));
        assert!(!is_lower_hex(b"0a1Gff"));
    }
}
