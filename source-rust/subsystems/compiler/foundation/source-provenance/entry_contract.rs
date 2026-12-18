// Length-prefixed BLAKE3 digest identifying an entry contract's source occurrence without granting package or declaration authority.

pub fn entry_contract_digest(manifest: &str, relative_source: &str, source: &[u8]) -> [u8; 32] {
    let mut digest = wire::crypto::blake3::Hasher::new();
    for bytes in [
        b"omega.program-entry-physical-contract-package-source.v1".as_slice(),
        manifest.as_bytes(),
        relative_source.as_bytes(),
        source,
    ] {
        digest.update(&(bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }
    digest.finalize().into()
}
