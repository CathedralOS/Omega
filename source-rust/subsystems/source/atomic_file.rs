// Shared by source formatting and transactional rewrites.
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDir, FollowSymlinks, OpenOptions as CapabilityOpenOptions},
};
use std::ffi::OsStr;
use std::io::Write;
use std::path::{Component, Path};
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(super) fn split_parent_and_normal_file_name<'a>(
    path: &'a Path,
    description: &str,
) -> std::io::Result<(&'a Path, &'a OsStr)> {
    let raw_text = path.to_str().unwrap_or("");
    if raw_text == "."
        || raw_text.ends_with(['/', '\\'])
        || raw_text.ends_with("/.")
        || raw_text.ends_with("\\.")
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} must end in a normal file name"),
        ));
    }
    let Some(Component::Normal(file_name)) = path.components().next_back() else {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} must end in a normal file name"),
        ));
    };
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok((parent, file_name))
}

// Write to a unique sibling temp file via an open parent directory handle, fsync
// it, preserve existing permissions, and atomically rename into place so crashes
// never leave truncated manifests or targets and symlink races cannot redirect writes.
pub(super) fn write_and_sync_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let (parent, file_name) = split_parent_and_normal_file_name(path, "target path")
        .map_err(|error| format!("cannot inspect target path {}: {error}", path.display()))?;
    let parent_dir =
        CapabilityDir::open_ambient_dir(parent, ambient_authority()).map_err(|error| {
            format!(
                "cannot open parent directory for target path {}: {error}",
                path.display()
            )
        })?;
    let existing_permissions = match parent_dir.symlink_metadata(file_name) {
        Ok(meta) => {
            if meta.is_symlink() || !meta.is_file() {
                return Err(format!(
                    "target path {} must be a regular file and not a symbolic link",
                    path.display()
                ));
            }
            Some(meta.permissions())
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            return Err(format!(
                "cannot inspect target path {}: {error}",
                path.display()
            ));
        }
    };
    let pid = std::process::id();
    let mut create_options = CapabilityOpenOptions::new();
    create_options
        .write(true)
        .create_new(true)
        .follow(FollowSymlinks::No);

    let mut temp_name = String::new();
    let mut temp_file = None;
    for _ in 0..64 {
        let sequence = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
        temp_name = format!(".omega-rewrite-tmp-{pid}-{sequence}");
        match parent_dir.open_with(&temp_name, &create_options) {
            Ok(file) => {
                temp_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                return Err(format!(
                    "cannot create staging file for {}: {error}",
                    path.display()
                ));
            }
        }
    }
    let mut file = temp_file
        .ok_or_else(|| format!("cannot allocate unique staging file for {}", path.display()))?;

    let write_result = (|| -> Result<(), String> {
        file.write_all(bytes)
            .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
        file.sync_all()
            .map_err(|error| format!("cannot sync {}: {error}", path.display()))?;
        if let Some(permissions) = existing_permissions {
            file.set_permissions(permissions).map_err(|error| {
                format!("cannot preserve permissions on {}: {error}", path.display())
            })?;
        }
        Ok(())
    })();

    drop(file);
    if let Err(error) = write_result {
        let _ = parent_dir.remove_file(&temp_name);
        return Err(error);
    }

    if let Err(error) = parent_dir.rename(&temp_name, &parent_dir, file_name) {
        #[cfg(windows)]
        #[allow(clippy::permissions_set_readonly_false)]
        if let Ok(mut permissions) = parent_dir
            .symlink_metadata(&temp_name)
            .map(|metadata| metadata.permissions())
            && permissions.readonly()
        {
            permissions.set_readonly(false);
            let _ = parent_dir.set_permissions(&temp_name, permissions);
        }
        let _ = parent_dir.remove_file(&temp_name);
        return Err(format!(
            "cannot atomically replace {}: {error}",
            path.display()
        ));
    }

    let _ = parent_dir.sync_all();

    Ok(())
}
