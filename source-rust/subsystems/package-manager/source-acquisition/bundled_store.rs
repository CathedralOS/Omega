/*
Custody-verified private store for immutable bundled Build/Product records and
pre-checked core state beneath `<current_user_cache_base()>/CathedralOS/Omega/`.
*/

use super::SourceResolveError;
use super::custody::platform::verify_capability_cache_node_owner_and_mode;
#[cfg(target_os = "macos")]
use super::custody::platform::verify_macos_open_cache_extended_acl_custody;
use super::custody::publication::{create_private_cache_directory, retain_private_cache_directory};
use super::custody::tree::{StorageCustodyKind, verify_retained_cache_custody_root};
use super::limits::STAGING_SEQUENCE;
use super::storage::current_user_cache_base;
use super::tree::filesystem::{IoResultAt, io_error, open_absolute_directory_nofollow};
use cap_std::fs::{Dir as CapabilityDirectory, OpenOptions as CapabilityOpenOptions};
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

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
        self.hasher.finalize().into()
    }
}

pub fn format_hex_digest(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &byte in digest {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

/// Private, custody-verified directory under `<current_user_cache_base()>/CathedralOS/Omega/<lane>`.
pub struct PrivateArtifactStoreRoot {
    root: PathBuf,
    dir: CapabilityDirectory,
}

impl PrivateArtifactStoreRoot {
    pub fn open_bundled_build_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "bundled-build-store", "v1"])
    }

    pub fn open_core_state_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "core-state-store", "v1"])
    }

    pub fn open_at(root: PathBuf) -> Result<Self, SourceResolveError> {
        let dir = ensure_private_directory_chain(&root)?;
        Ok(Self { root, dir })
    }

    fn open_omega_lane(segments: &[&str]) -> Result<Self, SourceResolveError> {
        let base = artifact_store_base()?;
        Self::open_omega_lane_at(base, segments)
    }

    fn open_omega_lane_at(base: PathBuf, segments: &[&str]) -> Result<Self, SourceResolveError> {
        std::fs::create_dir_all(&base).map_err(|error| io_error(&base, error))?;
        let mut current = base;
        let mut parent_dir = open_absolute_directory_nofollow(&current)
            .map_err(|error| io_error(&current, error))?;
        for segment in segments {
            current.push(segment);
            match create_private_cache_directory(&parent_dir, segment) {
                Ok(()) => {}
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(io_error(&current, error)),
            }
            parent_dir = retain_private_cache_directory(
                StorageCustodyKind::LocalSnapshot,
                &parent_dir,
                OsStr::new(segment),
                &current,
            )?;
        }
        verify_retained_cache_custody_root(
            &current,
            StorageCustodyKind::LocalSnapshot,
            &parent_dir,
            "bundled store root changed during verification",
        )?;
        Ok(Self {
            root: current,
            dir: parent_dir,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn read_verified_entry(
        &self,
        entry_name: &str,
        maximum_bytes: usize,
    ) -> Result<Option<Vec<u8>>, SourceResolveError> {
        let entry_path = self.root.join(entry_name);
        let metadata = match self.dir.symlink_metadata(entry_name) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(io_error(&entry_path, error)),
        };
        if metadata.file_type().is_symlink() || !metadata.is_file() {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record is not a concrete regular file",
            ));
        }
        verify_capability_cache_node_owner_and_mode(
            StorageCustodyKind::LocalSnapshot,
            &entry_path,
            &metadata,
        )?;
        let file = match self.dir.open(entry_name) {
            Ok(file) => file.into_std(),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(io_error(&entry_path, error)),
        };
        #[cfg(target_os = "macos")]
        verify_macos_open_cache_extended_acl_custody(
            StorageCustodyKind::LocalSnapshot,
            &entry_path,
            &file,
        )?;
        let open_meta = file.metadata().at(&entry_path)?;
        if !open_meta.is_file() {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record changed to a non-file during read",
            ));
        }
        if open_meta.len() > maximum_bytes as u64 {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record exceeds maximum byte limit",
            ));
        }
        let mut bytes = Vec::with_capacity(open_meta.len() as usize);
        let limit = (maximum_bytes as u64).saturating_add(1);
        file.take(limit).read_to_end(&mut bytes).at(&entry_path)?;
        if bytes.len() > maximum_bytes {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record grew past maximum byte limit during read",
            ));
        }
        Ok(Some(bytes))
    }

    pub fn write_verified_entry(
        &self,
        entry_name: &str,
        bytes: &[u8],
    ) -> Result<(), SourceResolveError> {
        let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let stage_name = format!(".stage-{}-{sequence}.tmp", std::process::id());
        let stage_path = self.root.join(&stage_name);
        let mut options = CapabilityOpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use cap_std::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut staged = self.dir.open_with(&stage_name, &options).at(&stage_path)?;
        let write_result = (|| -> Result<(), SourceResolveError> {
            staged.write_all(bytes).at(&stage_path)?;
            staged.sync_all().at(&stage_path)?;
            Ok(())
        })();
        drop(staged);
        if let Err(error) = write_result {
            let _ = self.dir.remove_file(&stage_name);
            return Err(error);
        }
        let entry_path = self.root.join(entry_name);
        if let Err(error) = self.dir.rename(&stage_name, &self.dir, entry_name) {
            let _ = self.dir.remove_file(&stage_name);
            return Err(io_error(&entry_path, error));
        }
        Ok(())
    }
}

fn artifact_store_base() -> Result<PathBuf, SourceResolveError> {
    match std::env::var_os("OMEGA_ARTIFACT_STORE_BASE") {
        Some(value) => {
            super::storage::absolute_path_from_environment("OMEGA_ARTIFACT_STORE_BASE", value)
        }
        None => current_user_cache_base(),
    }
}

fn ensure_private_directory_chain(
    target: &Path,
) -> Result<CapabilityDirectory, SourceResolveError> {
    let parent = target.parent().ok_or_else(|| {
        super::custody::tree::cache_custody_invalid(
            StorageCustodyKind::LocalSnapshot,
            target,
            "bundled store path has no parent directory",
        )
    })?;
    std::fs::create_dir_all(parent).map_err(|error| io_error(parent, error))?;
    let parent_dir =
        open_absolute_directory_nofollow(parent).map_err(|error| io_error(parent, error))?;
    let name = target.file_name().ok_or_else(|| {
        super::custody::tree::cache_custody_invalid(
            StorageCustodyKind::LocalSnapshot,
            target,
            "bundled store path has no directory name",
        )
    })?;
    match create_private_cache_directory(&parent_dir, name) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(error) => return Err(io_error(target, error)),
    }
    let dir = retain_private_cache_directory(
        StorageCustodyKind::LocalSnapshot,
        &parent_dir,
        name,
        target,
    )?;
    verify_retained_cache_custody_root(
        target,
        StorageCustodyKind::LocalSnapshot,
        &dir,
        "bundled store root failed custody check",
    )?;
    Ok(dir)
}

#[cfg(test)]
mod tests {
    use super::PrivateArtifactStoreRoot;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn private_store_reads_multiple_entries_and_rejects_oversized_or_symlink() {
        let temp = TemporaryDirectory::create("private-artifact-store", false).unwrap();
        let store_path = temp.path().canonicalize().unwrap().join("store");
        let root = PrivateArtifactStoreRoot::open_at(store_path.clone()).unwrap();

        root.write_verified_entry("first.bin", b"alpha").unwrap();
        root.write_verified_entry("second.bin", b"beta-payload")
            .unwrap();
        assert_eq!(
            root.read_verified_entry("first.bin", 16)
                .unwrap()
                .as_deref(),
            Some(b"alpha".as_slice())
        );
        assert_eq!(
            root.read_verified_entry("second.bin", 16)
                .unwrap()
                .as_deref(),
            Some(b"beta-payload".as_slice())
        );
        assert_eq!(root.read_verified_entry("missing.bin", 16).unwrap(), None);

        // Negative 1: reject entries larger than maximum_bytes.
        assert!(root.read_verified_entry("second.bin", 4).is_err());

        // Negative 2: reject symlinks inside the private store directory.
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(store_path.join("first.bin"), store_path.join("link.bin"))
                .unwrap();
            assert!(root.read_verified_entry("link.bin", 16).is_err());
        }
    }

    #[test]
    fn omega_lane_store_opens_nested_private_directory_and_round_trips() {
        let temp = TemporaryDirectory::create("omega-lane-store", false).unwrap();
        let base = temp.path().canonicalize().unwrap();
        let lane = PrivateArtifactStoreRoot::open_omega_lane_at(
            base.clone(),
            &["CathedralOS", "Omega", "bundled-build-store", "v1"],
        )
        .unwrap();
        lane.write_verified_entry("entry.bin", b"bundled-payload")
            .unwrap();
        assert_eq!(
            lane.read_verified_entry("entry.bin", 64)
                .unwrap()
                .as_deref(),
            Some(b"bundled-payload".as_slice())
        );
        // Reject relative base paths just like `artifact_store_base()` rejects relative env vars.
        assert!(
            super::super::storage::absolute_path_from_environment(
                "OMEGA_ARTIFACT_STORE_BASE",
                std::ffi::OsString::from("relative/cache"),
            )
            .is_err()
        );
    }
}
