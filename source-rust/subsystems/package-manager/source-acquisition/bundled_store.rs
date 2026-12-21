// Custody-verified private artifact store (`PrivateArtifactStoreRoot`) with atomic staging and bounded LRU eviction under `<current_user_cache_base()>/CathedralOS/Omega/`.

use super::SourceResolveError;
#[cfg(target_os = "macos")]
use super::custody::platform::verify_macos_open_cache_extended_acl_custody;
use super::custody::platform::{
    same_capability_file_identity, verify_capability_cache_node_owner_and_mode,
};
use super::custody::publication::{create_private_cache_directory, retain_private_cache_directory};
use super::custody::tree::{StorageCustodyKind, verify_retained_cache_custody_root};
use super::limits::STAGING_SEQUENCE;
use super::storage::current_user_cache_base;
use super::tree::filesystem::{IoResultAt, io_error, open_absolute_directory_nofollow};
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, FollowSymlinks, OpenOptions as CapabilityOpenOptions,
};
use std::ffi::OsStr;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::{Duration, SystemTime};
use wire::crypto::sha256::Sha256;

/// Default per-lane cache budget (16 GiB) so `core-state-store` and
/// `bundled-build-store` cannot grow without bound on long-lived developer hosts.
pub const DEFAULT_CACHE_MAX_BYTES: u64 = 16 * 1024 * 1024 * 1024;
/// Environment variable overriding [`DEFAULT_CACHE_MAX_BYTES`] in bytes.
pub const CACHE_MAX_BYTES_ENV: &str = "OMEGA_CACHE_MAX_BYTES";
/// After a store exceeds `max_bytes`, evict oldest entries down to 75% of cap
/// so subsequent writes do not re-trigger eviction immediately.
const CACHE_HIGH_WATER_NUMERATOR: u64 = 3;
const CACHE_HIGH_WATER_DENOMINATOR: u64 = 4;
/// Minimum mtime age before a cache hit refreshes mtime for LRU ordering.
const LRU_MTIME_REFRESH_INTERVAL: Duration = Duration::from_secs(60);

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

/// Private, custody-verified directory under `<current_user_cache_base()>/CathedralOS/Omega/<lane>`.
pub struct PrivateArtifactStoreRoot {
    root: PathBuf, // Canonical lane directory path used for diagnostics and custody re-checks.
    dir: CapabilityDirectory, // Retained capability handle bound to `root` at open time.
    max_bytes: u64, // LRU eviction cap in bytes; `u64::MAX` disables pruning.
}

impl PrivateArtifactStoreRoot {
    pub fn open_bundled_build_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "bundled-build-store", "v1"])
    }

    pub fn open_bundled_review_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "bundled-review-store", "v1"])
    }

    pub fn open_core_state_v1() -> Result<Self, SourceResolveError> {
        Self::open_omega_lane(&["CathedralOS", "Omega", "core-state-store", "v1"])
    }

    pub fn open_at(root: PathBuf) -> Result<Self, SourceResolveError> {
        let dir = ensure_private_directory_chain(&root)?;
        Ok(Self {
            root,
            dir,
            max_bytes: configured_cache_max_bytes(),
        })
    }

    #[cfg(test)]
    pub fn with_max_bytes(mut self, max_bytes: u64) -> Self {
        self.max_bytes = max_bytes;
        self
    }

    pub fn max_bytes(&self) -> u64 {
        self.max_bytes
    }

    fn open_omega_lane(segments: &[&str]) -> Result<Self, SourceResolveError> {
        let base = artifact_store_base()?;
        Self::open_omega_lane_at(base, segments)
    }

    fn open_omega_lane_at(base: PathBuf, segments: &[&str]) -> Result<Self, SourceResolveError> {
        super::storage::create_missing_private_directories(&base)
            .map_err(|error| io_error(&base, error))?;
        let base_meta = std::fs::symlink_metadata(&base).map_err(|error| io_error(&base, error))?;
        if base_meta.file_type().is_symlink() || !base_meta.is_dir() {
            return Err(io_error(
                &base,
                std::io::Error::other("cache base path must be a real directory"),
            ));
        }
        let mut current = std::fs::canonicalize(&base).map_err(|error| io_error(&base, error))?;
        let extra_len: usize = segments.iter().map(|segment| segment.len() + 1).sum();
        current.reserve(extra_len);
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
            max_bytes: configured_cache_max_bytes(),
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
        validate_entry_name(&self.root, entry_name)?;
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
        let mut open_options = CapabilityOpenOptions::new();
        open_options
            .read(true)
            .follow(FollowSymlinks::No)
            .nonblock(true);
        let capability_file = match self.dir.open_with(entry_name, &open_options) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(io_error(&entry_path, error)),
        };
        let open_capability_meta = capability_file.metadata().at(&entry_path)?;
        if !open_capability_meta.is_file()
            || !same_capability_file_identity(&metadata, &open_capability_meta)
        {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record changed between classification and no-follow open",
            ));
        }
        verify_capability_cache_node_owner_and_mode(
            StorageCustodyKind::LocalSnapshot,
            &entry_path,
            &open_capability_meta,
        )?;
        let file = capability_file.into_std();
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
        let expected_len = usize::try_from(open_meta.len()).map_err(|_| {
            super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record exceeds host addressable memory",
            )
        })?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(expected_len).map_err(|_| {
            super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "host cannot reserve memory for stored bundled record",
            )
        })?;
        let limit = (maximum_bytes as u64).saturating_add(1);
        (&file)
            .take(limit)
            .read_to_end(&mut bytes)
            .at(&entry_path)?;
        if bytes.len() > maximum_bytes {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &entry_path,
                "stored bundled record grew past maximum byte limit during read",
            ));
        }
        // Best-effort LRU refresh so active entries stay hot across builds.
        if let Ok(modified) = open_meta.modified() {
            let now = SystemTime::now();
            if now
                .duration_since(modified)
                .is_ok_and(|age| age >= LRU_MTIME_REFRESH_INTERVAL)
            {
                let _ = file.set_modified(now);
            }
        }
        Ok(Some(bytes))
    }

    pub fn write_verified_entry(
        &self,
        entry_name: &str,
        bytes: &[u8],
    ) -> Result<(), SourceResolveError> {
        self.write_verified_entry_unpruned(entry_name, bytes)?;
        let _ = self.prune_lru_best_effort(&[entry_name]);
        Ok(())
    }

    /// Write a batch of verified entries and enforce the LRU size cap once
    /// after the batch completes.
    pub fn write_verified_entries<'a>(
        &self,
        entries: impl IntoIterator<Item = (&'a str, &'a [u8])>,
    ) {
        let entries = entries.into_iter();
        let mut written = Vec::with_capacity(entries.size_hint().0);
        for (entry_name, bytes) in entries {
            if self
                .write_verified_entry_unpruned(entry_name, bytes)
                .is_ok()
            {
                written.push(entry_name);
            }
        }
        if !written.is_empty() {
            let _ = self.prune_lru_best_effort(&written);
        }
    }

    fn write_verified_entry_unpruned(
        &self,
        entry_name: &str,
        bytes: &[u8],
    ) -> Result<(), SourceResolveError> {
        const MAXIMUM_STAGE_ATTEMPTS: usize = 128;

        validate_entry_name(&self.root, entry_name)?;
        let mut options = CapabilityOpenOptions::new();
        options
            .write(true)
            .create_new(true)
            .follow(FollowSymlinks::No);
        #[cfg(unix)]
        {
            options.mode(0o600);
        }
        let pid = std::process::id();
        let mut staged_and_name = None;
        for _ in 0..MAXIMUM_STAGE_ATTEMPTS {
            let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let candidate = format!(".stage-{pid}-{sequence}.tmp");
            match self.dir.open_with(&candidate, &options) {
                Ok(file) => {
                    staged_and_name = Some((candidate, file));
                    break;
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(io_error(&self.root.join(&candidate), error)),
            }
        }
        let Some((stage_name, mut staged)) = staged_and_name else {
            return Err(super::custody::tree::cache_custody_invalid(
                StorageCustodyKind::LocalSnapshot,
                &self.root.join(entry_name),
                "artifact store staging name space exhausted",
            ));
        };
        let write_result = (|| -> Result<(), SourceResolveError> {
            staged
                .write_all(bytes)
                .map_err(|error| io_error(&self.root.join(&stage_name), error))?;
            staged
                .sync_all()
                .map_err(|error| io_error(&self.root.join(&stage_name), error))?;
            Ok(())
        })();
        drop(staged);
        if let Err(error) = write_result {
            let _ = self.dir.remove_file(&stage_name);
            return Err(error);
        }
        if let Err(error) = self.dir.rename(&stage_name, &self.dir, entry_name) {
            let _ = self.dir.remove_file(&stage_name);
            return Err(io_error(&self.root.join(entry_name), error));
        }
        Ok(())
    }

    /// Evict oldest regular entries by mtime when total store size exceeds
    /// `self.max_bytes`, reducing down to 75% of the cap. Never fails a build
    /// if a concurrent process removes or mutates an entry during pruning.
    pub fn prune_lru_best_effort(&self, protected_entries: &[&str]) -> u64 {
        if self.max_bytes == u64::MAX {
            return 0;
        }
        let Ok(entries) = self.dir.entries() else {
            return 0;
        };
        let protected_sorted: Option<Vec<&str>> = (protected_entries.len() > 4).then(|| {
            let mut sorted = protected_entries.to_vec();
            if !sorted.is_sorted() {
                sorted.sort_unstable();
            }
            sorted.dedup();
            sorted
        });
        let mut candidates: Vec<(platform_custody::capability::time::SystemTime, String, u64)> =
            Vec::new();
        let mut total_bytes = 0_u64;
        for entry in entries {
            let Ok(entry) = entry else {
                continue;
            };
            let Ok(name) = entry.file_name().into_string() else {
                continue;
            };
            // Never disturb in-flight staging files from concurrent writers.
            if name.starts_with(".stage-") {
                continue;
            }
            let Ok(metadata) = self.dir.symlink_metadata(&name) else {
                continue;
            };
            if metadata.file_type().is_symlink() || !metadata.is_file() {
                continue;
            }
            let Ok(modified) = metadata.modified() else {
                continue;
            };
            let byte_len = metadata.len();
            total_bytes = total_bytes.saturating_add(byte_len);
            let is_protected = if let Some(protected) = &protected_sorted {
                contains_sorted_str(protected, name.as_str())
            } else {
                protected_entries.iter().any(|protected| *protected == name)
            };
            if is_protected {
                continue;
            }
            candidates.push((modified, name, byte_len));
        }
        if total_bytes <= self.max_bytes {
            return 0;
        }
        let target_bytes = cache_high_water_bytes(self.max_bytes);
        candidates.sort_unstable_by(|left, right| {
            left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1))
        });
        let mut evicted_bytes = 0_u64;
        for (_, name, byte_len) in candidates {
            if total_bytes <= target_bytes {
                break;
            }
            match self.dir.remove_file(&name) {
                Ok(()) => {
                    total_bytes = total_bytes.saturating_sub(byte_len);
                    evicted_bytes = evicted_bytes.saturating_add(byte_len);
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    total_bytes = total_bytes.saturating_sub(byte_len);
                }
                Err(_) => {}
            }
        }
        evicted_bytes
    }
}

fn validate_entry_name(root: &Path, entry_name: &str) -> Result<(), SourceResolveError> {
    if entry_name.is_empty()
        || entry_name == "."
        || entry_name == ".."
        || entry_name.starts_with(".stage-")
        || entry_name.contains('/')
        || entry_name.contains('\\')
        || entry_name.contains('\0')
        || (cfg!(windows) && entry_name.contains(':'))
    {
        return Err(super::custody::tree::cache_custody_invalid(
            StorageCustodyKind::LocalSnapshot,
            &root.join(entry_name),
            "artifact store entry name must be a single non-staging filename",
        ));
    }
    Ok(())
}

fn contains_sorted_str(sorted: &[&str], target: &str) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return false;
    }
    match sorted[last_index].cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    sorted[1..last_index].binary_search(&target).is_ok()
}

fn configured_cache_max_bytes() -> u64 {
    let raw = std::env::var(CACHE_MAX_BYTES_ENV).ok();
    parse_cache_max_bytes(raw.as_deref())
}

fn parse_cache_max_bytes(raw: Option<&str>) -> u64 {
    raw.and_then(|value| value.trim().parse::<u64>().ok())
        .unwrap_or(DEFAULT_CACHE_MAX_BYTES)
}

// Computes `floor(max_bytes * 3 / 4)` without overflowing `u64` on large caps.
const fn cache_high_water_bytes(max_bytes: u64) -> u64 {
    (max_bytes / CACHE_HIGH_WATER_DENOMINATOR) * CACHE_HIGH_WATER_NUMERATOR
        + ((max_bytes % CACHE_HIGH_WATER_DENOMINATOR) * CACHE_HIGH_WATER_NUMERATOR)
            / CACHE_HIGH_WATER_DENOMINATOR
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
    super::storage::create_missing_private_directories(parent)
        .map_err(|error| io_error(parent, error))?;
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

            // Negative 3: reject group/world-writable files inside the private store directory.
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(
                store_path.join("second.bin"),
                std::fs::Permissions::from_mode(0o666),
            )
            .unwrap();
            assert!(root.read_verified_entry("second.bin", 64).is_err());

            // Negative 3b: reject FIFOs without blocking on open.
            let fifo_path = store_path.join("pipe.bin");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .unwrap();
            assert!(status.success());
            assert!(root.read_verified_entry("pipe.bin", 64).is_err());

            // Staging retries past colliding files and symlinks without overwriting symlink targets.
            let victim = temp.path().canonicalize().unwrap().join("victim.bin");
            std::fs::write(&victim, b"untouched").unwrap();
            let pid = std::process::id();
            let next_seq = super::STAGING_SEQUENCE.load(std::sync::atomic::Ordering::Relaxed);
            for offset in 0..8u64 {
                let colliding_stage =
                    store_path.join(format!(".stage-{pid}-{}.tmp", next_seq + offset));
                if offset % 2 == 0 {
                    std::fs::write(&colliding_stage, b"stale").unwrap();
                } else {
                    std::os::unix::fs::symlink(&victim, &colliding_stage).unwrap();
                }
            }
            root.write_verified_entry("after-collision.bin", b"fresh")
                .unwrap();
            assert_eq!(
                root.read_verified_entry("after-collision.bin", 16)
                    .unwrap()
                    .as_deref(),
                Some(b"fresh".as_slice())
            );
            assert_eq!(std::fs::read(&victim).unwrap(), b"untouched");
        }

        // Negative 4: reject empty, traversal, nested, NUL, and staging-prefixed entry names.
        for invalid in [
            "",
            ".",
            "..",
            "nested/entry.bin",
            "nested\\entry.bin",
            "bad\0name.bin",
            ".stage-1-0.tmp",
        ] {
            assert!(
                root.write_verified_entry(invalid, b"payload").is_err(),
                "write must reject invalid entry name `{invalid:?}`"
            );
            assert!(
                root.read_verified_entry(invalid, 64).is_err(),
                "read must reject invalid entry name `{invalid:?}`"
            );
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

    #[test]
    #[cfg(unix)]
    fn omega_lane_store_creates_missing_base_private_to_its_user() {
        use std::os::unix::fs::PermissionsExt;

        let temp = TemporaryDirectory::create("omega-lane-private-base", false).unwrap();
        let base = temp.path().canonicalize().unwrap().join("missing-cache");
        let _lane = PrivateArtifactStoreRoot::open_omega_lane_at(
            base.clone(),
            &["CathedralOS", "Omega", "bundled-review-store", "v1"],
        )
        .unwrap();
        let mode = std::fs::metadata(&base).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700, "{}", base.display());
    }

    #[test]
    fn bounded_lru_cache_evicts_oldest_entries_to_high_water_and_refreshes_reads() {
        use std::time::{Duration, SystemTime};

        let temp = TemporaryDirectory::create("bounded-lru-store", false).unwrap();
        let store_path = temp.path().canonicalize().unwrap().join("store");
        // 4 KiB cap; high-water mark is 75% (3 KiB).
        let root = PrivateArtifactStoreRoot::open_at(store_path.clone())
            .unwrap()
            .with_max_bytes(4 * 1024);
        assert_eq!(root.max_bytes(), 4 * 1024);

        let base_time = SystemTime::now() - Duration::from_secs(600);
        let set_age = |name: &str, offset_secs: u64| {
            let file = std::fs::OpenOptions::new()
                .write(true)
                .open(store_path.join(name))
                .unwrap();
            file.set_modified(base_time + Duration::from_secs(offset_secs))
                .unwrap();
        };

        // Insert 4 entries of 1 KiB each (total 4 KiB == cap, no eviction yet).
        for (index, name) in ["e1.bin", "e2.bin", "e3.bin", "e4.bin"].iter().enumerate() {
            let payload = vec![(index + 1) as u8; 1024];
            root.write_verified_entry(name, &payload).unwrap();
            set_age(name, (index as u64 + 1) * 10);
        }
        for name in ["e1.bin", "e2.bin", "e3.bin", "e4.bin"] {
            assert!(
                root.read_verified_entry(name, 2048).unwrap().is_some(),
                "{name} must remain present before cap is exceeded"
            );
        }
        // Restore explicit deterministic mtimes after the reads above (since reads refresh stale mtimes).
        for (index, name) in ["e1.bin", "e2.bin", "e3.bin", "e4.bin"].iter().enumerate() {
            set_age(name, (index as u64 + 1) * 10);
        }

        // 5th 1 KiB entry pushes total to 5 KiB > 4 KiB -> evicts oldest (e1, e2) down to 3 KiB.
        root.write_verified_entry("e5.bin", &vec![5u8; 1024])
            .unwrap();
        assert_eq!(root.read_verified_entry("e1.bin", 2048).unwrap(), None);
        assert_eq!(root.read_verified_entry("e2.bin", 2048).unwrap(), None);
        // Reading e3 (which is >60s old) refreshes its mtime to now, making e4 older than e3.
        assert_eq!(
            root.read_verified_entry("e3.bin", 2048).unwrap(),
            Some(vec![3u8; 1024])
        );
        assert!(root.read_verified_entry("e4.bin", 2048).unwrap().is_some());
        assert!(root.read_verified_entry("e5.bin", 2048).unwrap().is_some());

        // Set explicit ages where e4 is oldest, e5 second oldest, e3 newest (refreshed).
        set_age("e4.bin", 40);
        set_age("e5.bin", 50);
        set_age("e3.bin", 590);

        // Two more 1 KiB entries (e6, e7) push total to 5 KiB -> evicts oldest e4 and e5,
        // keeping refreshed e3 plus e6 and e7.
        root.write_verified_entry("e6.bin", &vec![6u8; 1024])
            .unwrap();
        set_age("e6.bin", 595);
        root.write_verified_entry("e7.bin", &vec![7u8; 1024])
            .unwrap();
        assert_eq!(root.read_verified_entry("e4.bin", 2048).unwrap(), None);
        assert_eq!(root.read_verified_entry("e5.bin", 2048).unwrap(), None);
        assert_eq!(
            root.read_verified_entry("e3.bin", 2048).unwrap(),
            Some(vec![3u8; 1024])
        );
        assert_eq!(
            root.read_verified_entry("e6.bin", 2048).unwrap(),
            Some(vec![6u8; 1024])
        );
        assert_eq!(
            root.read_verified_entry("e7.bin", 2048).unwrap(),
            Some(vec![7u8; 1024])
        );

        // Env parser honors valid overrides and falls back cleanly on unset/invalid values.
        assert_eq!(
            super::parse_cache_max_bytes(None),
            super::DEFAULT_CACHE_MAX_BYTES
        );
        assert_eq!(
            super::parse_cache_max_bytes(Some("not-a-number")),
            super::DEFAULT_CACHE_MAX_BYTES
        );
        assert_eq!(super::parse_cache_max_bytes(Some(" 8192 ")), 8192);
        assert_eq!(super::cache_high_water_bytes(4096), 3072);

        // OMEGA_CACHE_DIR redirects cache root when absolute, falls back when unset/empty,
        // and rejects relative paths.
        let fallback_dir = temp.path().canonicalize().unwrap().join("default-cache");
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
                Some(std::ffi::OsString::from("relative/omega-cache")),
                || Ok(fallback_dir.clone()),
            )
            .is_err()
        );
    }
}
