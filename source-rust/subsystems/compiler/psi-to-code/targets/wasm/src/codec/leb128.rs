// Encodes and decodes canonical WebAssembly LEB128 integers, UTF-8 names, and framed sections.

use core::fmt;
use std::sync::Arc;

/// Error returned while encoding or decoding canonical Wasm LEB128 integers or UTF-8 names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodecError {
    UnexpectedEof,
    OverlongLeb128,
    Leb128Overflow,
    InvalidUtf8,
    NonCanonicalLeb128,
    UnsupportedFeature(Arc<str>),
}

impl fmt::Display for CodecError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnexpectedEof => write!(formatter, "unexpected end of wasm byte stream"),
            Self::OverlongLeb128 => write!(formatter, "overlong LEB128 integer encoding"),
            Self::Leb128Overflow => write!(formatter, "LEB128 integer exceeds bit width"),
            Self::InvalidUtf8 => write!(formatter, "invalid UTF-8 sequence in wasm name"),
            Self::NonCanonicalLeb128 => {
                write!(formatter, "non-canonical trailing bits in LEB128 integer")
            }
            Self::UnsupportedFeature(msg) => {
                write!(formatter, "unsupported wasm codec feature: {msg}")
            }
        }
    }
}

impl std::error::Error for CodecError {}

// Most Wasm indices and small immediates fit in 7 bits; handle the single-byte case without
// entering the shift loop.
#[inline]
pub fn encode_u32(output_bytes: &mut Vec<u8>, mut value: u32) {
    if value < 0x80 {
        output_bytes.push(value as u8);
        return;
    }
    loop {
        let mut byte = (value & 0x7F) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output_bytes.push(byte);
        if value == 0 {
            break;
        }
    }
}

#[inline]
pub fn encode_u64(output_bytes: &mut Vec<u8>, mut value: u64) {
    if value < 0x80 {
        output_bytes.push(value as u8);
        return;
    }
    loop {
        let mut byte = (value & 0x7F) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output_bytes.push(byte);
        if value == 0 {
            break;
        }
    }
}

pub fn encode_i32(output_bytes: &mut Vec<u8>, mut value: i32) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
        output_bytes.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

pub fn encode_i64(output_bytes: &mut Vec<u8>, mut value: i64) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
        output_bytes.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

/// Encodes a signed 33-bit block type index (`BlockType::TypeIdx`).
pub fn encode_i33(output_bytes: &mut Vec<u8>, value: i64) {
    encode_i64(output_bytes, value);
}

pub fn encode_name(output_bytes: &mut Vec<u8>, name: &str) {
    encode_u32(
        output_bytes,
        u32::try_from(name.len()).expect("wasm name length fits u32"),
    );
    output_bytes.extend_from_slice(name.as_bytes());
}

pub fn encode_section(output_bytes: &mut Vec<u8>, id: u8, payload: &[u8]) {
    output_bytes.push(id);
    encode_u32(
        output_bytes,
        u32::try_from(payload.len()).expect("wasm section payload fits u32"),
    );
    output_bytes.extend_from_slice(payload);
}

#[inline]
pub fn decode_u32(bytes: &[u8], position: &mut usize) -> Result<u32, CodecError> {
    let first_byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
    *position += 1;
    if (first_byte & 0x80) == 0 {
        return Ok(u32::from(first_byte));
    }
    let mut result: u32 = u32::from(first_byte & 0x7F);
    let mut shift = 7u32;
    for byte_index in 1..5u32 {
        let byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
        *position += 1;
        // On the 5th byte of a u32, only the low 4 payload bits are valid (32 - 4*7 = 4);
        // continuation bit means >5 bytes (`OverlongLeb128`), and bits 4..6 mean value >= 2^32.
        if byte_index == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        if byte_index == 4 && (byte & 0x70) != 0 {
            return Err(CodecError::Leb128Overflow);
        }
        result |= u32::from(byte & 0x7F) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err(CodecError::OverlongLeb128)
}

#[inline]
pub fn decode_u64(bytes: &[u8], position: &mut usize) -> Result<u64, CodecError> {
    let first_byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
    *position += 1;
    if (first_byte & 0x80) == 0 {
        return Ok(u64::from(first_byte));
    }
    let mut result: u64 = u64::from(first_byte & 0x7F);
    let mut shift = 7u32;
    for byte_index in 1..10u32 {
        let byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
        *position += 1;
        if byte_index == 9 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        if byte_index == 9 && (byte & 0x7E) != 0 {
            return Err(CodecError::Leb128Overflow);
        }
        result |= u64::from(byte & 0x7F) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err(CodecError::OverlongLeb128)
}

pub fn decode_i32(bytes: &[u8], position: &mut usize) -> Result<i32, CodecError> {
    let mut result: i32 = 0;
    let mut shift = 0u32;
    for byte_index in 0..5u32 {
        let byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
        *position += 1;
        if byte_index == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i32::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            // Final byte of a 5-byte i32 holds 4 value bits (bit 3 is sign); unused bits 4..6
            // must all match the sign bit per the Wasm binary spec.
            if byte_index == 4 {
                let sign = (byte & 0x08) != 0;
                let unused = byte & 0x70;
                if (!sign && unused != 0) || (sign && unused != 0x70) {
                    return Err(CodecError::NonCanonicalLeb128);
                }
            }
            if shift < 32 && (byte & 0x40) != 0 {
                result |= !0i32 << shift;
            }
            return Ok(result);
        }
    }
    Err(CodecError::OverlongLeb128)
}

pub fn decode_i64(bytes: &[u8], position: &mut usize) -> Result<i64, CodecError> {
    let mut result: i64 = 0;
    let mut shift = 0u32;
    for byte_index in 0..10u32 {
        let byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
        *position += 1;
        if byte_index == 9 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i64::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            if byte_index == 9 {
                let sign = (byte & 0x01) != 0;
                let unused = byte & 0x7E;
                if (!sign && unused != 0) || (sign && unused != 0x7E) {
                    return Err(CodecError::NonCanonicalLeb128);
                }
            }
            if shift < 64 && (byte & 0x40) != 0 {
                result |= !0i64 << shift;
            }
            return Ok(result);
        }
    }
    Err(CodecError::OverlongLeb128)
}

pub fn decode_i33(bytes: &[u8], position: &mut usize) -> Result<i64, CodecError> {
    let mut result: i64 = 0;
    let mut shift = 0u32;
    for byte_index in 0..5u32 {
        let byte = *bytes.get(*position).ok_or(CodecError::UnexpectedEof)?;
        *position += 1;
        if byte_index == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i64::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            // Signed 33-bit block type index: 5th byte holds 5 bits (bit 4 is sign); unused
            // bits 5..6 must replicate that sign bit.
            if byte_index == 4 {
                let sign = (byte & 0x10) != 0;
                let unused = byte & 0x60;
                if (!sign && unused != 0) || (sign && unused != 0x60) {
                    return Err(CodecError::NonCanonicalLeb128);
                }
            }
            if shift < 64 && (byte & 0x40) != 0 {
                result |= !0i64 << shift;
            }
            return Ok(result);
        }
    }
    Err(CodecError::OverlongLeb128)
}

pub fn decode_name<'a>(bytes: &'a [u8], position: &mut usize) -> Result<&'a str, CodecError> {
    let len = decode_u32(bytes, position)? as usize;
    let end = position.checked_add(len).ok_or(CodecError::UnexpectedEof)?;
    let slice = bytes.get(*position..end).ok_or(CodecError::UnexpectedEof)?;
    *position = end;
    core::str::from_utf8(slice).map_err(|_| CodecError::InvalidUtf8)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leb128_fast_path_and_boundary_roundtrips() {
        let mut buf = Vec::new();
        for value in [0u32, 1, 42, 127, 128, 16_384, u32::MAX] {
            buf.clear();
            encode_u32(&mut buf, value);
            let mut pos = 0;
            assert_eq!(decode_u32(&buf, &mut pos), Ok(value));
            assert_eq!(pos, buf.len());
        }
        for value in [0u64, 1, 127, 128, u64::from(u32::MAX), u64::MAX] {
            buf.clear();
            encode_u64(&mut buf, value);
            let mut pos = 0;
            assert_eq!(decode_u64(&buf, &mut pos), Ok(value));
            assert_eq!(pos, buf.len());
        }
        for value in [i32::MIN, -65, -64, -1, 0, 63, 64, i32::MAX] {
            buf.clear();
            encode_i32(&mut buf, value);
            let mut pos = 0;
            assert_eq!(decode_i32(&buf, &mut pos), Ok(value));
            assert_eq!(pos, buf.len());
        }
        for value in [i64::MIN, -1, 0, 1, i64::MAX] {
            buf.clear();
            encode_i64(&mut buf, value);
            let mut pos = 0;
            assert_eq!(decode_i64(&buf, &mut pos), Ok(value));
            assert_eq!(pos, buf.len());
        }
    }

    #[test]
    fn leb128_rejects_malformed_and_invalid_utf8_inputs() {
        let mut pos = 0;
        assert_eq!(decode_u32(&[], &mut pos), Err(CodecError::UnexpectedEof));
        let mut pos = 0;
        assert_eq!(
            decode_u32(&[0x80, 0x80, 0x80, 0x80, 0x80], &mut pos),
            Err(CodecError::OverlongLeb128)
        );
        let mut pos = 0;
        assert_eq!(
            decode_u32(&[0x80, 0x80, 0x80, 0x80, 0x10], &mut pos),
            Err(CodecError::Leb128Overflow)
        );
        let mut pos = 0;
        assert_eq!(
            decode_i32(&[0x80, 0x80, 0x80, 0x80, 0x10], &mut pos),
            Err(CodecError::NonCanonicalLeb128)
        );
        let mut pos = 0;
        assert_eq!(
            decode_name(&[2, 0xC0, 0xAF], &mut pos),
            Err(CodecError::InvalidUtf8)
        );
    }
}
