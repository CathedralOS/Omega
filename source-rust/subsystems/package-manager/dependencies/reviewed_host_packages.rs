// We load a host-pinned application package lock under an approved BLAKE3
// digest and project its Product native and semantic providers for saved Psi
// programs.

use crate::lock::{PackageLock, PackageLockError, PackageLockRecoveryLimits};

/// A host can pin an existing application package lock for saved Psi programs.
/// Only the host selects this path and digest. Artifact and current-directory
/// contents play no part in selecting an installation.
pub struct ReviewedHostPackages {
    lock: PackageLock,
    approved_digest: [u8; 32], // Verified against the exact bytes parsed into `lock`, never reopened from disk.
}

impl ReviewedHostPackages {
    pub fn open(path: &std::path::Path, expected_blake3: &str) -> Result<Self, String> {
        use std::io::Read;
        if !path.is_absolute() {
            return Err("the host package lock path must be absolute".into());
        }
        let expected = decode_hex_digest_ignore_case(expected_blake3)
            .ok_or("the host package lock pin must be a 64-digit hexadecimal BLAKE3 digest")?;
        let limits = PackageLockRecoveryLimits::default();
        let path_metadata = std::fs::metadata(path).map_err(|error| {
            format!(
                "cannot inspect host package lock {}: {error}",
                path.display()
            )
        })?;
        if !path_metadata.is_file() {
            return Err(format!(
                "host package lock {} must be a regular file",
                path.display()
            ));
        }
        let file = std::fs::File::open(path).map_err(|error| {
            format!("cannot open host package lock {}: {error}", path.display())
        })?;
        let open_metadata = file.metadata().map_err(|error| {
            format!(
                "cannot inspect host package lock {}: {error}",
                path.display()
            )
        })?;
        if !open_metadata.is_file() {
            return Err(format!(
                "host package lock {} must be a regular file",
                path.display()
            ));
        }
        let initial_capacity =
            usize::try_from(open_metadata.len().min(limits.maximum_bytes as u64))
                .map_err(|_| PackageLockError::ByteLimitExceeded.to_string())?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(initial_capacity)
            .map_err(|_| "cannot allocate memory for host package lock".to_owned())?;
        file.take(limits.maximum_bytes as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|error| {
                format!("cannot read host package lock {}: {error}", path.display())
            })?;
        if bytes.len() > limits.maximum_bytes {
            return Err(PackageLockError::ByteLimitExceeded.to_string());
        }
        if crate::digest_encoder::content_identity(&bytes) != expected {
            return Err("host package lock differs from its approved BLAKE3 digest".into());
        }
        let text = std::str::from_utf8(&bytes)
            .map_err(|error| format!("host package lock text: {error}"))?;
        PackageLock::recover_text(text, limits)
            .map(|lock| Self {
                lock,
                approved_digest: expected,
            })
            .map_err(|error| error.to_string())
    }

    /// The host pin checked against the same bytes from which this installation
    /// was recovered. Retention must never reopen a potentially replaced file.
    pub fn approved_digest(&self) -> [u8; 32] {
        self.approved_digest
    }

    pub fn providers(
        &self,
        profile: target::TargetProfile,
    ) -> Result<host_provider_inputs::InstalledPackageProviders, String> {
        use declaration_scope::ProductDeclarationScope;
        let target = self.lock.target(profile).ok_or_else(|| {
            format!(
                "host package lock has no reviewed {} installation",
                profile.target_name()
            )
        })?;
        if !matches!(
            target.source().root_role(),
            crate::declarations::BuildDeclarationKind::Application
                | crate::declarations::BuildDeclarationKind::SharedLibrary
        ) {
            return Err(
                "host package permissions must come from an application or shared-library root"
                    .into(),
            );
        }
        let root = target.source().root().selected().key().identity();
        let mut packages = Vec::with_capacity(target.occurrences().len());
        let mut bindings = Vec::new();
        let mut root_grants = None;
        for occurrence in target
            .occurrences()
            .iter()
            .filter(|row| row.context().purpose().is_product())
        {
            let package = occurrence.acceptance().package();
            let compilation = occurrence.compilation();
            packages.push(package);
            bindings.extend(compilation.native_bindings().iter().cloned());
            if package == root {
                root_grants = Some(compilation.semantic_bindings());
            }
        }
        let dependencies = target
            .source()
            .dependency_requests()
            .iter()
            .filter(|edge| edge.purpose().is_product())
            .map(|edge| {
                (
                    edge.requester().identity(),
                    edge.selected().key().identity(),
                )
            });
        let declarations =
            ProductDeclarationScope::from_direct_dependencies(&packages, dependencies);
        let root_grants =
            root_grants.ok_or_else(|| PackageLockError::OccurrenceCoverage.to_string())?;
        let mut seen_roles = SeenRoleBitset::default();
        for binding in root_grants {
            if !declarations.allows_declaration_selection(binding.package(), binding.package()) {
                return Err(
                    "host semantic role names a package outside its Product dependencies".into(),
                );
            }
            if !seen_roles.insert_tag(binding.role().canonical_tag()) {
                return Err("host application supplies a semantic role more than once".into());
            }
        }
        Ok(host_provider_inputs::InstalledPackageProviders::new(
            profile,
            bindings,
            declarations,
            root_grants.into(),
        ))
    }
}

#[derive(Default)]
struct SeenRoleBitset {
    words: [u64; 4], // 256-bit set indexed by `u8` canonical semantic role tag.
}

impl SeenRoleBitset {
    #[inline]
    fn insert_tag(&mut self, canonical_tag: u8) -> bool {
        let word_index = usize::from(canonical_tag >> 6);
        let bit_mask = 1u64 << (canonical_tag & 63);
        let word = &mut self.words[word_index];
        if (*word & bit_mask) != 0 {
            return false;
        }
        *word |= bit_mask;
        true
    }
}

fn decode_hex_digest_ignore_case(text: &str) -> Option<[u8; 32]> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut digest = [0u8; 32];
    let (pairs, _) = bytes.as_chunks::<2>();
    for (slot, &[high_nibble, low_nibble]) in digest.iter_mut().zip(pairs) {
        let high = ascii_hex_nibble(high_nibble)?;
        let low = ascii_hex_nibble(low_nibble)?;
        *slot = (high << 4) | low;
    }
    Some(digest)
}

fn ascii_hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::SeenRoleBitset;

    #[test]
    fn seen_role_bitset_tracks_unsorted_tags_and_rejects_duplicates() {
        let mut seen_roles = SeenRoleBitset::default();
        for tag in [255u8, 10, 64, 1, 191, 63, 128, 0, 2, 3] {
            assert!(seen_roles.insert_tag(tag));
        }
        for duplicate in [0u8, 1, 10, 63, 64, 128, 191, 255] {
            assert!(!seen_roles.insert_tag(duplicate));
        }
        assert!(seen_roles.insert_tag(127));
    }

    #[test]
    fn open_rejects_directories_and_named_pipes_without_blocking() {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "reviewed-host-packages",
            false,
        )
        .unwrap();
        let zero_digest = "0".repeat(64);

        let dir_error = super::ReviewedHostPackages::open(temp.path(), &zero_digest)
            .err()
            .expect("directory must be rejected");
        assert!(dir_error.contains("regular file"), "{dir_error}");

        #[cfg(unix)]
        {
            let fifo_path = temp.path().join("pipe.lock");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .unwrap();
            assert!(status.success());
            let fifo_error = super::ReviewedHostPackages::open(&fifo_path, &zero_digest)
                .err()
                .expect("FIFO must be rejected without blocking");
            assert!(fifo_error.contains("regular file"), "{fifo_error}");
        }
    }
}
