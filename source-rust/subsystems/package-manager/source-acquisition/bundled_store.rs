/*
Custody-verified private store for immutable bundled Build/Product records and
pre-checked core state beneath `<current_user_cache_base()>/CathedralOS/Omega/`.
*/

use super::SourceResolveError;
use super::custody::platform::verify_capability_cache_node_owner_and_mode;
#[cfg(target_os = "macos")]
use super::custody::platform::verify_macos_open_cache_extended_acl_custody;
use super::custody::publication::{create_private_cache_directory, retain_private_cache_directory};
use super::custody::tree::{
    StorageCustodyKind, read_bounded_cache_record_from_open_directory, verify_cache_custody_root,
    verify_retained_cache_custody_root,
};
use super::limits::STAGING_SEQUENCE;
use super::storage::current_user_cache_base;
use super::tree::filesystem::{IoResultAt, io_error, open_absolute_directory_nofollow};
use cap_std::fs::{Dir as CapabilityDirectory, OpenOptions as CapabilityOpenOptions};
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::io::Write;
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
}

impl PrivateArtifactStoreRoot {
    pub fn open_bundled_build_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "bundled-build-store", "v1"])
    }

    pub fn open_core_state_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "core-state-store", "v1"])
    }

    pub fn open_at(root: PathBuf) -> Result<Self, SourceResolveError> {
        ensure_private_directory_chain(&root)?;
        Ok(Self { root })
    }

    fn open_omega_lane(segments: &[&str]) -> Result<Self, SourceResolveError> {
        let base = current_user_cache_base()?;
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
        Ok(Self { root: current })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn read_verified_entry(
        &self,
        entry_name: &str,
        maximum_bytes: usize,
    ) -> Result<Option<Vec<u8>>, SourceResolveError> {
        verify_cache_custody_root(&self.root, StorageCustodyKind::LocalSnapshot)?;
        let dir = open_absolute_directory_nofollow(&self.root)
            .map_err(|error| io_error(&self.root, error))?;
        verify_retained_cache_custody_root(
            &self.root,
            StorageCustodyKind::LocalSnapshot,
            &dir,
            "bundled store root changed during read",
        )?;
        let entry_path = self.root.join(entry_name);
        let metadata = match dir.symlink_metadata(entry_name) {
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
        #[cfg(target_os = "macos")]
        {
            let file = dir.open(entry_name).at(&entry_path)?;
            verify_macos_open_cache_extended_acl_custody(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                &file.into_std(),
            )?;
        }
        let bytes = read_bounded_cache_record_from_open_directory(
            StorageCustodyKind::LocalSnapshot,
            &dir,
            &self.root,
            Path::new(entry_name),
            maximum_bytes,
        )?;
        Ok(Some(bytes))
    }

    pub fn write_verified_entry(
        &self,
        entry_name: &str,
        bytes: &[u8],
    ) -> Result<(), SourceResolveError> {
        verify_cache_custody_root(&self.root, StorageCustodyKind::LocalSnapshot)?;
        let dir = open_absolute_directory_nofollow(&self.root)
            .map_err(|error| io_error(&self.root, error))?;
        verify_retained_cache_custody_root(
            &self.root,
            StorageCustodyKind::LocalSnapshot,
            &dir,
            "bundled store root changed before write",
        )?;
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
        let mut staged = dir.open_with(&stage_name, &options).at(&stage_path)?;
        let write_result = (|| -> Result<(), SourceResolveError> {
            staged.write_all(bytes).at(&stage_path)?;
            staged.sync_all().at(&stage_path)?;
            Ok(())
        })();
        drop(staged);
        if let Err(error) = write_result {
            let _ = dir.remove_file(&stage_name);
            return Err(error);
        }
        let entry_path = self.root.join(entry_name);
        if let Err(error) = dir.rename(&stage_name, &dir, entry_name) {
            let _ = dir.remove_file(&stage_name);
            return Err(io_error(&entry_path, error));
        }
        Ok(())
    }
}

fn ensure_private_directory_chain(target: &Path) -> Result<(), SourceResolveError> {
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
    )
}

#[allow(dead_code)]
fn _keep_cap_dir_type(_: &CapabilityDirectory) {}
