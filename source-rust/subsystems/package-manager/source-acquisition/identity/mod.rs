/*
We define stable package-source lineages (`SourceLineage`), immutable source
resolutions (`ImmutableSourceResolution`), and domain-separated SHA-256 identity
digests.

`domain_digest!` generates 32-byte digest wrappers that expose borrowed digest
bytes directly without formatting scratch. `decode_hex` validates length and
ASCII hex characters up front and allocates the exact decoded byte count.
*/

/*
Package lockfiles and review records must bind a package to a canonical source
lineage regardless of whether the operator wrote an HTTPS or SSH Git locator,
while keeping workspace members and host-local external paths distinct.
Separating lineage normalization (`git`, `local`, `locator`) from content
resolution (`resolution`) ensures lock verification and cache keys never
conflate transport syntax with authenticated source content.
*/

/*
- Git and known-host lineage normalization: `git`, `locator`
- Workspace member and external local lineages: `local`
- Authenticated commit/tree and content resolutions: `resolution`
*/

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
    for (slot, &[hi, lo]) in decoded.iter_mut().zip(pairs) {
        let high = hex_value(hi)?;
        let low = hex_value(lo)?;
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
    let len = bytes.len() * 2;
    for (index, &byte) in bytes.iter().enumerate() {
        buffer[index * 2] = HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    std::str::from_utf8(&buffer[..len]).expect("lowercase ASCII hex digits are valid UTF-8")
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
