// We define stable package-source lineages (`SourceLineage`), immutable source
// resolutions (`ImmutableSourceResolution`), and domain-separated 32-byte
// identity digests.
//
// `domain_digest!` stamps out 32-byte digest wrappers whose `derive` feeds a
// caller-supplied domain tag before the canonical evidence and exposes the raw
// `[u8; 32]` directly without formatting scratch. `hash_field` and
// `hash_optional_field` prefix every slice with its big-endian `u64` length
// (plus a presence byte for optional fields) so adjacent variable-length fields
// cannot collide across boundaries. `decode_hex_fixed` validates exact ASCII
// hex length up front into a stack array, and `encode_hex_into` formats into a
// caller-owned 64-byte scratch buffer to avoid heap allocation on hot paths.
//
// Package lockfiles and review records must bind a package to one canonical
// source lineage regardless of whether the operator wrote an HTTPS, SSH URL, or
// SCP-like Git locator, while keeping workspace members and host-local external
// paths distinct. Separating lineage normalization (`git`, `local`, `locator`)
// from content resolution (`resolution`) keeps lock verification and cache keys
// from conflating transport syntax with authenticated source content.
//
// Module layout and tests:
// - `git`, `locator`: Git transport parsing and known-host lineage normalization.
// - `local`: workspace-member and external-local lineages and digests.
// - `resolution`: authenticated Git commit/tree and content resolutions.
// - `tests`: unit coverage for normalization, path invariants, and digests.

macro_rules! domain_digest {
    ($name:ident, $domain:expr) => {
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub fn derive(canonical_evidence: &[u8]) -> Self {
                let mut hasher =
                    crate::source_acquisition::digest_encoder::DomainDigestEncoder::new(b"");
                hasher.bytes($domain);
                hasher.bytes(canonical_evidence);
                Self(hasher.finish())
            }

            pub fn parse_hex(value: &str) -> Result<Self, IdentityError> {
                let bytes = decode_hex_fixed::<32>(value).ok_or(IdentityError::InvalidDigest)?;
                Ok(Self(bytes))
            }

            pub fn to_hex(&self) -> String {
                encode_hex(&self.0)
            }

            pub const fn digest(&self) -> &[u8; 32] {
                &self.0
            }
        }
    };
}

pub(crate) mod digest;
mod error;
mod git;
mod local;
mod locator;
mod resolution;

pub use error::IdentityError;
pub use git::{GitTransport, SourceLineage};
pub use local::{
    ExternalLocalLineage, ExternalSourceContext, SourceContentDigest, SourceRelativePath,
    WorkspaceLineageIdentity, WorkspaceMemberLineage,
};
pub use resolution::{GitCommitId, GitObjectIdAlgorithm, GitTreeId, ImmutableSourceResolution};

pub(super) fn hash_field(hasher: &mut wire::crypto::blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_be_bytes());
    hasher.update(bytes);
}

pub(super) fn hash_optional_field(hasher: &mut wire::crypto::blake3::Hasher, bytes: Option<&[u8]>) {
    match bytes {
        Some(bytes) => {
            hasher.update(&[1]);
            hash_field(hasher, bytes);
        }
        None => {
            hasher.update(&[0]);
        }
    }
}

pub(super) fn decode_hex_fixed<const N: usize>(value: &str) -> Option<[u8; N]> {
    let bytes = value.as_bytes();
    if bytes.len() != N * 2 {
        return None;
    }
    let mut decoded = [0u8; N];
    let (pairs, _) = bytes.as_chunks::<2>();
    for (slot, &[high_byte, low_byte]) in decoded.iter_mut().zip(pairs) {
        let high = hex_value(high_byte)?;
        let low = hex_value(low_byte)?;
        *slot = (high << 4) | low;
    }
    Some(decoded)
}

pub(crate) fn hex_value(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

pub(super) fn encode_hex_into<'a>(bytes: &[u8], buffer: &'a mut [u8; 64]) -> &'a str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    debug_assert!(bytes.len() <= 32);
    let hex_digit_count = bytes.len() * 2;
    for (index, &byte) in bytes.iter().enumerate() {
        buffer[index * 2] = HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    std::str::from_utf8(&buffer[..hex_digit_count])
        .expect("lowercase ASCII hex digits are valid UTF-8")
}

pub(super) fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = Vec::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        encoded.push(HEX[(byte >> 4) as usize]);
        encoded.push(HEX[(byte & 0x0f) as usize]);
    }
    String::from_utf8(encoded).expect("lowercase ASCII hex digits are valid UTF-8")
}

#[cfg(test)]
mod tests;
