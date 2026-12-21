// Private cache staging (`PendingCacheEntry`, `ProvisionalCacheDirectory`) and atomic directory publication from a retained parent handle.

use super::lock::verify_retained_cache_parent_path;
use super::platform::{
    same_capability_file_identity, verify_capability_cache_node_owner_and_mode,
    verify_macos_open_cache_extended_acl_custody,
};
#[cfg(test)]
use super::tree::verify_cache_custody_root;
use super::tree::{StorageCustodyKind, cache_custody_invalid};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::error::cache_invalid;
use crate::source_acquisition::limits::STAGING_SEQUENCE;
use crate::source_acquisition::snapshot::permissions::remove_unpublished;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
#[cfg(test)]
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, DirBuilder as CapabilityDirBuilder, Metadata as CapabilityMetadata,
};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
#[cfg(test)]
pub(crate) fn publish_cache_directory(
    kind: StorageCustodyKind,
    parent: &Path,
    staged: &Path,
    publication: &Path,
) -> Result<(), SourceResolveError> {
    verify_cache_custody_root(parent, kind)?;
    let directory = open_absolute_directory_nofollow(parent)
        .map_err(|error| cache_custody_invalid(kind, parent, error.to_string()))?;
    let staged_name = direct_cache_child_name(kind, parent, staged)?;
    let publication_name = direct_cache_child_name(kind, parent, publication)?;
    publish_cache_directory_from_open_parent(
        kind,
        parent,
        &directory,
        staged_name,
        publication_name,
        None,
        || {},
    )
}

pub(crate) fn validate_direct_child_name(
    kind: StorageCustodyKind,
    parent: &Path,
    name: &OsStr,
    context: &'static str,
) -> Result<(), SourceResolveError> {
    let bytes = name.as_encoded_bytes();
    if bytes.is_empty()
        || bytes.contains(&0)
        || bytes.contains(&b'/')
        || bytes.contains(&b'\\')
        || (cfg!(windows) && bytes.contains(&b':'))
    {
        return Err(cache_custody_invalid(kind, &parent.join(name), context));
    }
    let mut components = Path::new(name).components();
    match (components.next(), components.next()) {
        (Some(std::path::Component::Normal(_)), None) => Ok(()),
        _ => Err(cache_custody_invalid(kind, &parent.join(name), context)),
    }
}

pub(crate) fn direct_cache_child_name<'a>(
    kind: StorageCustodyKind,
    parent: &Path,
    child: &'a Path,
) -> Result<&'a OsStr, SourceResolveError> {
    let relative = child.strip_prefix(parent).map_err(|_| {
        cache_custody_invalid(
            kind,
            child,
            "cache publication is outside its retained parent",
        )
    })?;
    let mut components = relative.components();
    let name = match (components.next(), components.next()) {
        (Some(std::path::Component::Normal(name)), None) => name,
        _ => {
            return Err(cache_custody_invalid(
                kind,
                child,
                "cache publication is not a direct child of its retained parent",
            ));
        }
    };
    Ok(name)
}

pub(crate) fn retained_cache_directory_exists(
    kind: StorageCustodyKind,
    parent: &CapabilityDirectory,
    name: &OsStr,
    path: &Path,
) -> Result<bool, SourceResolveError> {
    match parent.symlink_metadata(name) {
        Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => Err(
            cache_custody_invalid(kind, path, "cache entry is not a concrete directory"),
        ),
        Ok(_) => Ok(true),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(io_error(path, error)),
    }
}

// Invokes `on_renamed` immediately after the rename so retained-stage owners
// retarget drop cleanup to the published name before any post-rename check or
// `fsync` can fail.
pub(crate) fn publish_cache_directory_from_open_parent(
    kind: StorageCustodyKind,
    parent: &Path,
    directory: &CapabilityDirectory,
    staged_name: &OsStr,
    publication_name: &OsStr,
    expected_staged: Option<&CapabilityMetadata>,
    on_renamed: impl FnOnce(),
) -> Result<(), SourceResolveError> {
    validate_direct_child_name(
        kind,
        parent,
        staged_name,
        "cache publication stage is not a direct child of its retained parent",
    )?;
    validate_direct_child_name(
        kind,
        parent,
        publication_name,
        "cache publication destination is not a direct child of its retained parent",
    )?;
    let staged_path = parent.join(staged_name);
    let publication_path = parent.join(publication_name);
    let staged_metadata = directory.symlink_metadata(staged_name).at(&staged_path)?;
    if staged_metadata.file_type().is_symlink() || !staged_metadata.is_dir() {
        return Err(cache_custody_invalid(
            kind,
            &staged_path,
            "cache publication stage is not a concrete directory",
        ));
    }
    if expected_staged
        .is_some_and(|expected| !same_capability_file_identity(expected, &staged_metadata))
    {
        return Err(cache_custody_invalid(
            kind,
            &staged_path,
            "cache publication stage no longer identifies the retained directory",
        ));
    }
    match directory.symlink_metadata(publication_name) {
        Ok(_) => {
            return Err(cache_custody_invalid(
                kind,
                &publication_path,
                "cache publication destination already exists",
            ));
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(io_error(&publication_path, error)),
    }

    directory
        .rename(staged_name, directory, publication_name)
        .at(&publication_path)?;
    on_renamed();
    let published_metadata = directory
        .symlink_metadata(publication_name)
        .at(&publication_path)?;
    if !published_metadata.is_dir()
        || !same_capability_file_identity(&staged_metadata, &published_metadata)
    {
        return Err(cache_custody_invalid(
            kind,
            &publication_path,
            "published cache directory does not identify the staged directory",
        ));
    }
    synchronize_cache_parent(directory, parent)?;
    Ok(())
}

// Reopens `.` as a readable handle because Linux capability directory handles
// use `O_PATH` and cannot be `fsync`ed directly.
#[cfg(unix)]
pub(crate) fn synchronize_directory(directory: &CapabilityDirectory) -> std::io::Result<()> {
    directory.open(".")?.into_std().sync_all()
}

#[cfg(unix)]
fn synchronize_cache_parent(
    directory: &CapabilityDirectory,
    parent: &Path,
) -> Result<(), SourceResolveError> {
    synchronize_directory(directory).at(parent)
}

#[cfg(not(unix))]
fn synchronize_cache_parent(
    _directory: &CapabilityDirectory,
    _parent: &Path,
) -> Result<(), SourceResolveError> {
    Ok(())
}

pub(crate) struct PendingCacheEntry {
    pub(crate) root: PathBuf,
    pub(crate) parent: CapabilityDirectory,
    pub(crate) directory: Option<CapabilityDirectory>, // Taken before rename so Windows does not hold an open handle on the staged dir.
    pub(crate) retained_identity: CapabilityMetadata, // Verified inode/file-index identity of the stage so drop cleanup never deletes a foreign directory.
    pub(crate) stage_name: OsString,
    pub(crate) published: bool, // When false on drop, `stage_name` is removed as an unpublished leftover.
}

impl PendingCacheEntry {
    pub(crate) fn create(
        store_dir: &Path,
        store_directory: &CapabilityDirectory,
        _store_identity: &str,
    ) -> Result<Self, SourceResolveError> {
        let parent = store_directory.try_clone().map_err(|error| {
            cache_invalid(
                store_dir,
                format!("could not retain the Git cache publication parent: {error}"),
            )
        })?;
        for _ in 0..128 {
            let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            // Omit the 64-byte cache identity from the stage name so canonical
            // cache roots stay within Windows child-process path limits.
            let stage_name =
                OsString::from(format!(".git-stage-{}-{sequence}", std::process::id()));
            let root = store_dir.join(&stage_name);
            match create_private_cache_directory(&parent, &stage_name) {
                Ok(()) => {
                    let provisional = ProvisionalCacheDirectory::new(&parent, &stage_name);
                    let directory = retain_private_cache_directory(
                        StorageCustodyKind::Git,
                        &parent,
                        &stage_name,
                        &root,
                    )?;
                    let retained_identity = directory.dir_metadata().at(&root)?;
                    provisional.disarm();
                    return Ok(Self {
                        root,
                        parent,
                        directory: Some(directory),
                        retained_identity,
                        stage_name,
                        published: false,
                    });
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(io_error(&root, error)),
            }
        }
        Err(cache_invalid(
            store_dir,
            "could not allocate a unique Git cache staging directory",
        ))
    }

    pub(crate) fn directory(&self) -> Result<&CapabilityDirectory, SourceResolveError> {
        self.directory
            .as_ref()
            .ok_or_else(|| cache_invalid(&self.root, "Git cache stage handle is absent"))
    }

    pub(crate) fn create_private_directory(
        &self,
        name: &str,
        path: &Path,
    ) -> Result<(), SourceResolveError> {
        let directory = self.directory()?;
        create_private_cache_directory(directory, name).at(path)?;
        let provisional = ProvisionalCacheDirectory::new(directory, OsStr::new(name));
        retain_private_cache_directory(StorageCustodyKind::Git, directory, OsStr::new(name), path)?;
        provisional.disarm();
        Ok(())
    }

    pub(crate) fn verify_path_identity(&self) -> Result<CapabilityMetadata, SourceResolveError> {
        let retained = self.directory()?.dir_metadata().at(&self.root)?;
        let named = self
            .parent
            .symlink_metadata(&self.stage_name)
            .at(&self.root)?;
        if !named.is_dir() || !same_capability_file_identity(&retained, &named) {
            return Err(cache_invalid(
                &self.root,
                "Git cache stage pathname no longer identifies the retained directory",
            ));
        }
        Ok(retained)
    }

    fn verify_parent_path_identity(&self, store_dir: &Path) -> Result<(), SourceResolveError> {
        verify_retained_cache_parent_path(StorageCustodyKind::Git, store_dir, &self.parent)
    }

    pub(crate) fn verify_ambient_path_identity(
        &self,
        store_dir: &Path,
    ) -> Result<(), SourceResolveError> {
        self.verify_parent_path_identity(store_dir)?;
        self.verify_path_identity().map(|_| ())
    }

    pub(crate) fn publish(
        &mut self,
        store_dir: &Path,
        entry_root: &Path,
        entry_name: &OsStr,
    ) -> Result<(), SourceResolveError> {
        let retained = self.verify_path_identity()?;
        drop(self.directory.take());
        let renamed = std::cell::Cell::new(false);
        let publication_result = publish_cache_directory_from_open_parent(
            StorageCustodyKind::Git,
            store_dir,
            &self.parent,
            &self.stage_name,
            entry_name,
            Some(&retained),
            || renamed.set(true),
        );
        if renamed.get() {
            self.stage_name = entry_name.to_os_string();
            self.root = entry_root.to_path_buf();
        }
        publication_result?;
        let published = self.parent.symlink_metadata(entry_name).at(entry_root)?;
        if !same_capability_file_identity(&retained, &published) {
            return Err(cache_invalid(
                entry_root,
                "published Git cache entry does not identify the retained stage",
            ));
        }
        self.published = true;
        Ok(())
    }
}

pub(crate) struct ProvisionalCacheDirectory<'a> {
    pub(crate) parent: &'a CapabilityDirectory,
    pub(crate) name: &'a OsStr,
    pub(crate) armed: bool,
}

impl<'a> ProvisionalCacheDirectory<'a> {
    pub(crate) fn new(parent: &'a CapabilityDirectory, name: &'a OsStr) -> Self {
        Self {
            parent,
            name,
            armed: true,
        }
    }

    pub(crate) fn disarm(mut self) {
        self.armed = false;
    }
}

impl Drop for ProvisionalCacheDirectory<'_> {
    fn drop(&mut self) {
        if self.armed {
            let _ = self.parent.remove_dir_all(self.name);
        }
    }
}

impl Drop for PendingCacheEntry {
    fn drop(&mut self) {
        if !self.published {
            remove_unpublished(
                self.directory.take(),
                &self.parent,
                &self.stage_name,
                Some(&self.retained_identity),
            );
        }
    }
}

pub(crate) fn create_private_cache_directory(
    parent: &CapabilityDirectory,
    name: impl AsRef<Path>,
) -> std::io::Result<()> {
    #[cfg(not(target_os = "wasi"))]
    {
        #[cfg_attr(not(unix), allow(unused_mut))]
        let mut builder = CapabilityDirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        parent.create_dir_with(name, &builder)
    }
    #[cfg(target_os = "wasi")]
    {
        parent.create_dir(name)
    }
}

pub(crate) fn retain_private_cache_directory(
    kind: StorageCustodyKind,
    parent: &CapabilityDirectory,
    name: &OsStr,
    path: &Path,
) -> Result<CapabilityDirectory, SourceResolveError> {
    let parent_path = path.parent().unwrap_or(path);
    validate_direct_child_name(
        kind,
        parent_path,
        name,
        "private cache directory name is not a direct child of its retained parent",
    )?;
    let classified = parent.symlink_metadata(name).at(path)?;
    let directory = parent
        .open_dir_nofollow(name)
        .map_err(|error| cache_custody_invalid(kind, path, error.to_string()))?;
    #[cfg_attr(not(unix), allow(unused_mut))]
    let mut opened = directory.dir_metadata().at(path)?;
    if !classified.is_dir() || !same_capability_file_identity(&classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "private cache directory changed while being retained",
        ));
    }
    // Verify ownership and refuse group/other-writable directories BEFORE any
    // permission tightening so an externally writable pre-existing directory is
    // never silently laundered back to 0700.
    verify_capability_cache_node_owner_and_mode(kind, path, &opened)?;
    #[cfg(unix)]
    {
        if opened.mode() & 0o7777 != 0o700 {
            parent
                .set_permissions(
                    name,
                    platform_custody::capability::fs::Permissions::from_mode(0o700),
                )
                .at(path)?;
            let retained = parent.symlink_metadata(name).at(path)?;
            if !same_capability_file_identity(&retained, &opened) {
                return Err(cache_custody_invalid(
                    kind,
                    path,
                    "private cache directory changed while being retained",
                ));
            }
            opened = directory.dir_metadata().at(path)?;
        }
    }
    verify_capability_cache_node_owner_and_mode(kind, path, &opened)?;
    #[cfg(unix)]
    {
        if opened.mode() & 0o7777 != 0o700 {
            return Err(cache_custody_invalid(
                kind,
                path,
                "private cache directory does not have exact mode 0700",
            ));
        }
    }
    verify_macos_open_cache_extended_acl_custody(
        kind,
        path,
        &directory.try_clone().at(path)?.into_std_file(),
    )?;
    Ok(directory)
}
