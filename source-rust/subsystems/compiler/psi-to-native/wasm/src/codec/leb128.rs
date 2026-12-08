//! Canonical LEB128 integer and UTF-8 name encoding/decoding for `.wasm` binaries.

use core::fmt;

/// Error returned while encoding or decoding canonical Wasm LEB128 integers or UTF-8 names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodecError {
    UnexpectedEof,
    OverlongLeb128,
    Leb128Overflow,
    InvalidUtf8,
    NonCanonicalLeb128,
    UnsupportedFeature(String),
}

impl fmt::Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnexpectedEof => write!(f, "unexpected end of wasm byte stream"),
            Self::OverlongLeb128 => write!(f, "overlong LEB128 integer encoding"),
            Self::Leb128Overflow => write!(f, "LEB128 integer exceeds bit width"),
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 sequence in wasm name"),
            Self::NonCanonicalLeb128 => write!(f, "non-canonical trailing bits in LEB128 integer"),
            Self::UnsupportedFeature(msg) => write!(f, "unsupported wasm codec feature: {msg}"),
        }
    }
}

impl std::error::Error for CodecError {}

pub fn encode_u32(out: &mut Vec<u8>, mut value: u32) {
    loop {
        let mut byte = (value & 0x7F) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

pub fn encode_u64(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let mut byte = (value & 0x7F) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

pub fn encode_i32(out: &mut Vec<u8>, mut value: i32) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

pub fn encode_i64(out: &mut Vec<u8>, mut value: i64) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

/// Encodes a signed 33-bit block type index (`BlockType::TypeIdx`).
pub fn encode_i33(out: &mut Vec<u8>, value: i64) {
    encode_i64(out, value);
}

pub fn encode_name(out: &mut Vec<u8>, name: &str) {
    encode_u32(
        out,
        u32::try_from(name.len()).expect("wasm name length fits u32"),
    );
    out.extend_from_slice(name.as_bytes());
}

pub fn encode_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    encode_u32(
        out,
        u32::try_from(payload.len()).expect("wasm section payload fits u32"),
    );
    out.extend_from_slice(payload);
}

pub fn decode_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, CodecError> {
    let mut result: u32 = 0;
    let mut shift = 0u32;
    for byte_idx in 0..5u32 {
        let byte = *bytes.get(*pos).ok_or(CodecError::UnexpectedEof)?;
        *pos += 1;
        if byte_idx == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        if byte_idx == 4 && (byte & 0x70) != 0 {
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

pub fn decode_u64(bytes: &[u8], pos: &mut usize) -> Result<u64, CodecError> {
    let mut result: u64 = 0;
    let mut shift = 0u32;
    for byte_idx in 0..10u32 {
        let byte = *bytes.get(*pos).ok_or(CodecError::UnexpectedEof)?;
        *pos += 1;
        if byte_idx == 9 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        if byte_idx == 9 && (byte & 0x7E) != 0 {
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

pub fn decode_i32(bytes: &[u8], pos: &mut usize) -> Result<i32, CodecError> {
    let mut result: i32 = 0;
    let mut shift = 0u32;
    for byte_idx in 0..5u32 {
        let byte = *bytes.get(*pos).ok_or(CodecError::UnexpectedEof)?;
        *pos += 1;
        if byte_idx == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i32::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            if byte_idx == 4 {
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

pub fn decode_i64(bytes: &[u8], pos: &mut usize) -> Result<i64, CodecError> {
    let mut result: i64 = 0;
    let mut shift = 0u32;
    for byte_idx in 0..10u32 {
        let byte = *bytes.get(*pos).ok_or(CodecError::UnexpectedEof)?;
        *pos += 1;
        if byte_idx == 9 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i64::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            if byte_idx == 9 {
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

pub fn decode_i33(bytes: &[u8], pos: &mut usize) -> Result<i64, CodecError> {
    let mut result: i64 = 0;
    let mut shift = 0u32;
    for byte_idx in 0..5u32 {
        let byte = *bytes.get(*pos).ok_or(CodecError::UnexpectedEof)?;
        *pos += 1;
        if byte_idx == 4 && (byte & 0x80) != 0 {
            return Err(CodecError::OverlongLeb128);
        }
        result |= i64::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            if byte_idx == 4 {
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

pub fn decode_name<'a>(bytes: &'a [u8], pos: &mut usize) -> Result<&'a str, CodecError> {
    let len = decode_u32(bytes, pos)? as usize;
    let end = pos.checked_add(len).ok_or(CodecError::UnexpectedEof)?;
    let slice = bytes.get(*pos..end).ok_or(CodecError::UnexpectedEof)?;
    *pos = end;
    core::str::from_utf8(slice).map_err(|_| CodecError::InvalidUtf8)
}
