// Git object-ID parsing (`SHA-1` 40-hex and `SHA-256` 64-hex) and collision-
// checked object hashing (`sha1_checked` for SHA-1, `sha2` for SHA-256).

use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::identity::GitObjectIdAlgorithm;
#[cfg(test)]
use crate::source_acquisition::identity::digest::format_hex;
use wire::crypto::sha1_checked::Sha1 as CheckedSha1;
use wire::crypto::sha256::Sha256;

pub(crate) fn verify_git_object_identity(
    expected: &str,
    kind: &[u8],
    payload: &[u8],
    algorithm: GitObjectIdAlgorithm,
) -> Result<(), SourceResolveError> {
    verify_git_object_identity_with_message(
        expected,
        kind,
        payload,
        algorithm,
        "object bytes do not match the declared object ID",
    )
}

pub(crate) fn verify_git_object_identity_with_message(
    expected: &str,
    kind: &[u8],
    payload: &[u8],
    algorithm: GitObjectIdAlgorithm,
    mismatch_message: &'static str,
) -> Result<(), SourceResolveError> {
    if git_object_algorithm(expected)? != algorithm {
        return Err(git_object_invalid(
            expected,
            "object ID uses a different hash algorithm than its graph",
        ));
    }
    let digest = compute_git_object_digest(kind, payload, algorithm)?;
    let mut hex_buffer = [0u8; 64];
    let computed = encode_lower_hex(digest.as_slice(), &mut hex_buffer);
    if computed != expected.as_bytes() {
        return Err(git_object_invalid(expected, mismatch_message));
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn git_object_identity(
    kind: &[u8],
    payload: &[u8],
    algorithm: GitObjectIdAlgorithm,
) -> Result<String, SourceResolveError> {
    let digest = compute_git_object_digest(kind, payload, algorithm)?;
    Ok(format_hex(digest.as_slice()))
}

enum GitDigestBytes {
    Sha1([u8; 20]),
    Sha256([u8; 32]),
}

impl GitDigestBytes {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Sha1(bytes) => bytes,
            Self::Sha256(bytes) => bytes,
        }
    }
}

fn compute_git_object_digest(
    kind: &[u8],
    payload: &[u8],
    algorithm: GitObjectIdAlgorithm,
) -> Result<GitDigestBytes, SourceResolveError> {
    let mut digits = [0u8; 20];
    let length = format_decimal_usize(payload.len(), &mut digits);
    match algorithm {
        GitObjectIdAlgorithm::Sha1 => {
            // Use collision-detecting SHA-1 so SHAttered-style collision
            // payloads are rejected even when the digest matches.
            let mut hasher = CheckedSha1::new();
            hasher.update(kind);
            hasher.update(b" ");
            hasher.update(length);
            hasher.update([0]);
            hasher.update(payload);
            let result = hasher.try_finalize();
            if result.has_collision() {
                return Err(git_object_invalid(
                    "sha1-collision",
                    "Git object bytes match a known SHA-1 collision attack",
                ));
            }
            let mut bytes = [0u8; 20];
            bytes.copy_from_slice(result.hash());
            Ok(GitDigestBytes::Sha1(bytes))
        }
        GitObjectIdAlgorithm::Sha256 => {
            let mut hasher = Sha256::new();
            hasher.update(kind);
            hasher.update(b" ");
            hasher.update(length);
            hasher.update([0]);
            hasher.update(payload);
            Ok(GitDigestBytes::Sha256(hasher.finalize()))
        }
    }
}

// Format decimal object lengths into a stack buffer to avoid per-object heap
// allocations when hashing every entry in a tree.
fn format_decimal_usize(mut value: usize, digits: &mut [u8; 20]) -> &[u8] {
    let mut cursor = digits.len();
    loop {
        cursor -= 1;
        digits[cursor] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    &digits[cursor..]
}

fn encode_lower_hex<'a>(bytes: &[u8], output_bytes: &'a mut [u8; 64]) -> &'a [u8] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut cursor = 0usize;
    for &byte in bytes {
        output_bytes[cursor] = HEX[(byte >> 4) as usize];
        output_bytes[cursor + 1] = HEX[(byte & 0x0f) as usize];
        cursor += 2;
    }
    &output_bytes[..cursor]
}

#[cfg(test)]
pub(crate) fn finalize_checked_sha1(hasher: CheckedSha1) -> Result<String, SourceResolveError> {
    let result = hasher.try_finalize();
    if result.has_collision() {
        return Err(git_object_invalid(
            "sha1-collision",
            "Git object bytes match a known SHA-1 collision attack",
        ));
    }
    Ok(format_hex(result.hash()))
}

pub(crate) fn git_object_algorithm(oid: &str) -> Result<GitObjectIdAlgorithm, SourceResolveError> {
    if !is_object_id(oid) {
        return Err(git_object_invalid(oid, "object ID has an invalid spelling"));
    }
    Ok(if oid.len() == 40 {
        GitObjectIdAlgorithm::Sha1
    } else {
        GitObjectIdAlgorithm::Sha256
    })
}

pub(super) fn decode_git_object_id_into(
    oid: &str,
    algorithm: GitObjectIdAlgorithm,
    output_bytes: &mut Vec<u8>,
) -> Result<(), SourceResolveError> {
    let expected_len = match algorithm {
        GitObjectIdAlgorithm::Sha1 => 40,
        GitObjectIdAlgorithm::Sha256 => 64,
    };
    if oid.len() != expected_len {
        let _ = git_object_algorithm(oid)?;
        return Err(git_object_invalid(
            oid,
            "child object uses a different hash algorithm than its tree",
        ));
    }
    output_bytes.reserve(expected_len / 2);
    for &[hi, lo] in oid.as_bytes().as_chunks::<2>().0 {
        let high = crate::source_acquisition::identity::hex_value(hi)
            .ok_or_else(|| git_object_invalid(oid, "object ID has an invalid spelling"))?;
        let low = crate::source_acquisition::identity::hex_value(lo)
            .ok_or_else(|| git_object_invalid(oid, "object ID has an invalid spelling"))?;
        output_bytes.push((high << 4) | low);
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn decode_git_object_id(
    oid: &str,
    algorithm: GitObjectIdAlgorithm,
) -> Result<Vec<u8>, SourceResolveError> {
    let mut out = Vec::with_capacity(oid.len() / 2);
    decode_git_object_id_into(oid, algorithm, &mut out)?;
    Ok(out)
}

pub(crate) fn is_object_id(value: &str) -> bool {
    matches!(value.len(), 40 | 64) && value.bytes().all(|byte| byte.is_ascii_hexdigit())
}

pub(crate) fn git_object_invalid(
    oid: impl Into<String>,
    message: impl Into<String>,
) -> SourceResolveError {
    SourceResolveError::GitObjectInvalid {
        oid: oid.into(),
        message: message.into(),
    }
}
