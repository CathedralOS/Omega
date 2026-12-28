// Length-framed u64-LE byte encoding shared by identities retained with a Build evaluation.

pub fn push_framed(output_bytes: &mut Vec<u8>, bytes: &[u8]) {
    crate::filesystem_authority::codec_bytes::push_encoded(
        output_bytes,
        (bytes.len() as u64).to_le_bytes(),
    );
    output_bytes.extend_from_slice(bytes);
}
