// Retained private directory custody (`RetainedStorageRoot` and `RetainedStorageLane`) beneath `<cache_base>/CathedralOS/Omega/source/v1`.

use super::SourceResolveError;
use super::custody::publication::{create_private_cache_directory, retain_private_cache_directory};
use super::custody::tree::{StorageCustodyKind, verify_retained_cache_custody_root};
use crate::source_acquisition::tree::filesystem::{
    IoResultAt, io_error, open_absolute_directory_nofollow,
};
use platform_custody::capability::fs::Dir as CapabilityDirectory;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

const STORAGE_COMPONENTS: &[&str] = &["CathedralOS", "Omega", "source", "v1"];

#[derive(Debug)]
pub(crate) struct RetainedStorageRoot {
    path: PathBuf,                  // Canonical absolute path of the private storage root.
    directory: CapabilityDirectory, // Open no-follow handle pinned to the root inode/file-index.
}

impl RetainedStorageRoot {
    pub(crate) fn create_beneath(base: &Path) -> Result<Self, SourceResolveError> {
        if !base.is_absolute() {
            return Err(SourceResolveError::PrivateStorageUnavailable {
                message: format!("per-user cache base `{}` is not absolute", base.display()),
            });
        }
        create_missing_private_directories(base).at(base)?;
        let canonical_base = base.canonicalize().at(base)?;
        let mut directory =
            open_absolute_directory_nofollow(&canonical_base).at(&canonical_base)?;
        let mut root = canonical_base;
        let extra_len: usize = STORAGE_COMPONENTS
            .iter()
            .map(|component| component.len() + 1)
            .sum();
        root.reserve(extra_len);

        for component in STORAGE_COMPONENTS {
            root.push(component);
            match create_private_cache_directory(&directory, component) {
                Ok(()) => {}
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(io_error(&root, error)),
            }
            directory = retain_private_cache_directory(
                StorageCustodyKind::Git,
                &directory,
                OsStr::new(component),
                &root,
            )?;
        }

        Ok(Self {
            path: root,
            directory,
        })
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn create_lane(
        &self,
        name: &str,
        kind: StorageCustodyKind,
    ) -> Result<RetainedStorageLane, SourceResolveError> {
        RetainedStorageLane::create(&self.path, &self.directory, name, kind)
    }

    pub(crate) fn verify_path_identity(&self) -> Result<(), SourceResolveError> {
        verify_retained_cache_custody_root(
            &self.path,
            StorageCustodyKind::Git,
            &self.directory,
            "private resolver root pathname no longer identifies its retained directory",
        )
    }
}

#[derive(Debug)]
pub struct RetainedStorageLane {
    path: PathBuf,                  // Canonical absolute path of this storage lane.
    directory: CapabilityDirectory, // Retained no-follow handle for child operations.
    kind: StorageCustodyKind,       // Selects Git vs. local-snapshot custody validation rules.
}

impl RetainedStorageLane {
    fn create(
        root: &Path,
        root_directory: &CapabilityDirectory,
        name: &str,
        kind: StorageCustodyKind,
    ) -> Result<Self, SourceResolveError> {
        let path = root.join(name);
        match create_private_cache_directory(root_directory, name) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(io_error(&path, error)),
        }
        let directory =
            retain_private_cache_directory(kind, root_directory, OsStr::new(name), &path)?;
        let lane = Self {
            path,
            directory,
            kind,
        };
        lane.verify_path_identity()?;
        Ok(lane)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn directory(&self) -> &CapabilityDirectory {
        &self.directory
    }

    pub fn retain_child(&self, name: &str) -> Result<Self, SourceResolveError> {
        self.verify_path_identity()?;
        let child = Self::create(&self.path, &self.directory, name, self.kind)?;
        self.verify_path_identity()?;
        Ok(child)
    }

    pub fn verify_path_identity(&self) -> Result<(), SourceResolveError> {
        verify_retained_cache_custody_root(
            &self.path,
            self.kind,
            &self.directory,
            "private resolver lane pathname no longer identifies its retained directory",
        )
    }

    #[cfg(windows)]
    pub(crate) fn verify_direct_child_identity(
        &self,
        parent: &RetainedStorageRoot,
    ) -> Result<(), SourceResolveError> {
        super::custody::tree::verify_retained_cache_child_custody_root(
            &parent.path,
            &parent.directory,
            &self.path,
            self.kind,
            &self.directory,
            "private resolver lane pathname no longer identifies its retained directory",
        )
    }
}

// Cache custody refuses a group- or world-writable ancestor, so a cache base the
// resolver creates must not take its mode from the user's umask: under the
// common umask 002 an ordinary `create_dir_all` would make a base the next
// custody check refuses. Directories that already exist keep their mode.
pub(super) fn create_missing_private_directories(base: &Path) -> std::io::Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(base)
}

pub const USER_STORAGE_DIR_ENV: &str = "OMEGA_CACHE_DIR";

pub fn current_user_cache_base() -> Result<PathBuf, SourceResolveError> {
    resolve_user_storage_base(
        std::env::var_os(USER_STORAGE_DIR_ENV),
        platform_default_user_cache_base,
    )
}

pub(super) fn resolve_user_storage_base(
    override_dir: Option<OsString>,
    platform_default: impl FnOnce() -> Result<PathBuf, SourceResolveError>,
) -> Result<PathBuf, SourceResolveError> {
    match override_dir {
        Some(value) if !value.is_empty() => {
            absolute_path_from_environment(USER_STORAGE_DIR_ENV, value)
        }
        _ => platform_default(),
    }
}

#[cfg(target_os = "windows")]
fn platform_default_user_cache_base() -> Result<PathBuf, SourceResolveError> {
    absolute_environment_path("LOCALAPPDATA")
}

#[cfg(target_os = "macos")]
fn platform_default_user_cache_base() -> Result<PathBuf, SourceResolveError> {
    absolute_environment_path("HOME").map(|mut home| {
        home.push("Library");
        home.push("Caches");
        home
    })
}

#[cfg(all(unix, not(target_os = "macos")))]
fn platform_default_user_cache_base() -> Result<PathBuf, SourceResolveError> {
    match std::env::var_os("XDG_CACHE_HOME") {
        Some(value) => absolute_path_from_environment("XDG_CACHE_HOME", value),
        None => absolute_environment_path("HOME").map(|mut home| {
            home.push(".cache");
            home
        }),
    }
}

#[cfg(all(not(unix), not(target_os = "windows")))]
fn platform_default_user_cache_base() -> Result<PathBuf, SourceResolveError> {
    Err(SourceResolveError::PrivateStorageUnavailable {
        message: "this platform has no compiler-owned per-user cache location".to_owned(),
    })
}

fn absolute_environment_path(name: &'static str) -> Result<PathBuf, SourceResolveError> {
    let value =
        std::env::var_os(name).ok_or_else(|| SourceResolveError::PrivateStorageUnavailable {
            message: format!("required host location `{name}` is absent"),
        })?;
    absolute_path_from_environment(name, value)
}

pub(super) fn absolute_path_from_environment(
    name: &'static str,
    value: OsString,
) -> Result<PathBuf, SourceResolveError> {
    let path = PathBuf::from(value);
    if path.is_absolute() {
        Ok(path)
    } else {
        Err(SourceResolveError::PrivateStorageUnavailable {
            message: format!("host location `{name}` is not absolute"),
        })
    }
}
