// Domain-separated SHA-256 hashing and hex formatting helpers for source acquisition.

use wire::crypto::sha256::Sha256;

/// Domain-separated SHA-256 hasher for bundled store keys and payload commitments.
pub struct DomainSha256 {
    hasher: Sha256,
}

impl DomainSha256 {
    pub fn new(domain: &[u8]) -> Self {
        let mut hasher = Sha256::new();
        hasher.update((domain.len() as u64).to_le_bytes());
        hasher.update(domain);
        Self { hasher }
    }

    pub fn update_bytes(&mut self, bytes: &[u8]) {
        self.hasher.update((bytes.len() as u64).to_le_bytes());
        self.hasher.update(bytes);
    }

    pub fn update_u64(&mut self, value: u64) {
        self.hasher.update(value.to_le_bytes());
    }

    pub fn update_bool(&mut self, value: bool) {
        self.hasher.update([u8::from(value)]);
    }

    pub fn finish(self) -> [u8; 32] {
        self.hasher.finalize()
    }
}

pub fn format_hex_digest(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut bytes = vec![0u8; 64];
    for (pair, &byte) in bytes.as_chunks_mut::<2>().0.iter_mut().zip(digest.iter()) {
        pair[0] = HEX[(byte >> 4) as usize];
        pair[1] = HEX[(byte & 0x0f) as usize];
    }
    String::from_utf8(bytes).expect("hex digits are valid ASCII")
}

#[cfg(test)]
mod tests {
    use super::{DomainSha256, format_hex_digest};
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn domain_sha256_separates_domains_and_formats_lowercase_hex() {
        let digest = |domain: &[u8], payload: &[u8], number: u64, flag: bool| {
            let mut hasher = DomainSha256::new(domain);
            hasher.update_bytes(payload);
            hasher.update_u64(number);
            hasher.update_bool(flag);
            hasher.finish()
        };
        let base = digest(b"domain-a", b"payload", 7, true);
        assert_eq!(base, digest(b"domain-a", b"payload", 7, true));
        assert_ne!(base, digest(b"domain-b", b"payload", 7, true));
        assert_ne!(base, digest(b"domain-a", b"other", 7, true));
        assert_ne!(base, digest(b"domain-a", b"payload", 8, true));
        assert_ne!(base, digest(b"domain-a", b"payload", 7, false));

        let hex = format_hex_digest(&base);
        assert_eq!(hex.len(), 64);
        assert!(
            hex.bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        );
    }

    #[test]
    fn user_storage_base_honors_override_and_rejects_relative_paths() {
        let temp = TemporaryDirectory::create("user-storage-base", false).unwrap();
        let fallback_dir = temp.path().canonicalize().unwrap().join("default-storage");
        let external_dir = temp.path().canonicalize().unwrap().join("external-volume");
        assert_eq!(
            super::super::storage::resolve_user_storage_base(
                Some(external_dir.as_os_str().to_os_string()),
                || Ok(fallback_dir.clone()),
            )
            .unwrap(),
            external_dir
        );
        assert_eq!(
            super::super::storage::resolve_user_storage_base(None, || Ok(fallback_dir.clone()))
                .unwrap(),
            fallback_dir
        );
        assert_eq!(
            super::super::storage::resolve_user_storage_base(
                Some(std::ffi::OsString::new()),
                || Ok(fallback_dir.clone()),
            )
            .unwrap(),
            fallback_dir
        );
        assert!(
            super::super::storage::resolve_user_storage_base(
                Some(std::ffi::OsString::from("relative/omega-storage")),
                || Ok(fallback_dir.clone()),
            )
            .is_err()
        );
        assert!(
            super::super::storage::absolute_path_from_environment(
                "OMEGA_ARTIFACT_STORE_BASE",
                std::ffi::OsString::from("relative/storage"),
            )
            .is_err()
        );
    }
}
