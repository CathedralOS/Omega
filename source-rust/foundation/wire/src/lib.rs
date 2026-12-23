// We share the low-level byte framing, bounded decoding, hashing, and macro
// helpers used across compiler artifact formats (`#![deny(unsafe_code)]`, with
// `unsafe` allowed strictly inside `crypto::{blake3,sha256}::simd`).
// `cursor::Cursor` reads little-endian fields from a borrowed slice and
// advances only after all bytes of a fixed-width read are present. For counted
// sequences, `Cursor::counted` divides the remaining byte count by the minimum
// encoded element width before accepting the count, avoiding overflow from
// multiplying an untrusted count. `digest_encoder::DomainDigestEncoder`
// prefixes variable-width fields with a little-endian `u64` byte length so
// distinct field boundaries cannot alias under concatenation; fixed-width
// fields already have unambiguous boundaries. `fnv1a::Fnv1a` provides
// non-cryptographic incremental hashing, `crypto` provides BLAKE3 (with scoped
// AVX2/SSE4.1/NEON chunk-compression kernels and a pure-safe scalar fallback),
// SHA-256, and collision-checked SHA-1, and the declarative macros
// (`record_views!`, `tagged_vocabulary!`, `tag_from_all!`,
// `invalid_error_display!`, `fixed_error_display!`) keep record accessors,
// closed `#[repr(u8)]` wire enums, and leaf decode errors in lockstep.

// Each artifact format owns its own tags, field order, allocation policy,
// element validation, and digest domain tags. We intentionally stop at
// target-neutral byte framing, bounds checks, and hashing rather than imposing
// a shared schema or serialization framework.

//! Write a tagged header and one counted field, then check the count before
//! reading the field's elements.
//!
//! ```
//! use wire::{codec_bytes, cursor::Cursor};
//!
//! let mut bytes = Vec::new();
//! codec_bytes::encode_header(&mut bytes, b"EXAMPLE\0", 1);
//! codec_bytes::push_count_u32(&mut bytes, 1);
//! codec_bytes::push_encoded(&mut bytes, 513u16.to_le_bytes());
//!
//! let mut input = Cursor::new(&bytes);
//! assert_eq!(input.take(8).unwrap(), b"EXAMPLE\0");
//! assert_eq!(input.u32().unwrap(), 1);
//! assert_eq!(input.counted(2).unwrap(), 1);
//! assert_eq!(input.u16().unwrap(), 513);
//! assert_eq!(input.remaining(), 0);
//! ```

#![deny(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod codec_bytes;
pub mod crypto;
pub mod cursor;
pub mod digest_encoder;

#[cfg(test)]
mod tests {
    use super::{
        cursor::Cursor,
        digest_encoder::{DomainDigestEncoder, hex},
    };

    #[test]
    fn digest_preserves_the_standard_blake3_byte_protocol() {
        let mut digest = DomainDigestEncoder::new(b"");
        digest.raw(b"abc");
        assert_eq!(
            hex(&digest.finish()),
            "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
        );
    }

    #[test]
    fn framed_fields_do_not_alias_concatenated_fields() {
        let mut left = DomainDigestEncoder::new(b"record\0");
        left.bytes(b"ab");
        left.bytes(b"c");
        let mut right = DomainDigestEncoder::new(b"record\0");
        right.bytes(b"a");
        right.bytes(b"bc");
        assert_ne!(left.finish(), right.finish());
    }

    #[test]
    fn an_incomplete_read_does_not_consume_the_remaining_input() {
        let mut cursor = Cursor::new(&[1, 2, 3]);
        assert_eq!(cursor.byte().unwrap(), 1);
        assert!(cursor.u32().is_err());
        assert_eq!(cursor.remaining(), 2);
        assert_eq!(cursor.u16().unwrap(), 0x0302);
    }

    #[test]
    fn header_option_u128_and_hex_roundtrip() {
        let mut bytes = Vec::new();
        super::codec_bytes::encode_header(&mut bytes, b"OMEGA\0\0\0", 7);
        super::codec_bytes::encode_option_u64(&mut bytes, Some(0x0102_0304_0506_0708));
        super::codec_bytes::encode_option_u64(&mut bytes, None);
        super::codec_bytes::push_encoded(
            &mut bytes,
            0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128.to_le_bytes(),
        );

        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.take(8).unwrap(), b"OMEGA\0\0\0");
        assert_eq!(cursor.u32().unwrap(), 7);
        assert_eq!(cursor.byte().unwrap(), 1);
        assert_eq!(cursor.u64().unwrap(), 0x0102_0304_0506_0708);
        assert_eq!(cursor.byte().unwrap(), 0);
        assert_eq!(
            cursor.u128().unwrap(),
            0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128
        );
        assert_eq!(cursor.remaining(), 0);
        assert_eq!(hex(&[]), "");
        assert_eq!(hex(&[0x00, 0x0a, 0xff]), "000aff");
    }
}

mod error_display;
mod record_views;
mod tagged_vocabulary;

pub mod fnv1a;
