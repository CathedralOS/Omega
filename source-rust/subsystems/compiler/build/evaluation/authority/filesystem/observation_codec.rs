// Length-framed u64-LE byte encoding shared by identities retained with a Build evaluation.

pub fn push_framed(out: &mut Vec<u8>, bytes: &[u8]) {
    crate::filesystem_authority::codec_bytes::push_encoded(out, (bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}
