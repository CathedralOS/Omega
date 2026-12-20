// Path custody checks for resolver executable selection and working-root
// preparation: requires absolute, lexically canonical paths within a 32 KiB
// platform-encoded byte ceiling that sit outside all package-controlled roots.

use std::io;
use std::path::{Path, PathBuf};

const RESOLVER_EXECUTION_PATH_BYTE_LIMIT: usize = 32 * 1024;

pub(crate) fn require_absolute(path: &Path, name: &str) -> io::Result<()> {
    if !path.is_absolute() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{name} is not absolute"),
        ));
    }
    Ok(())
}

pub(crate) fn require_lexically_canonical_bounded_path(path: &Path, name: &str) -> io::Result<()> {
    if path_encoding_length(path) > RESOLVER_EXECUTION_PATH_BYTE_LIMIT {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{name} exceeds its fixed encoding limit"),
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        if !is_lexically_canonical_unix_bytes(path.as_os_str().as_bytes()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{name} is not lexically canonical"),
            ));
        }
        Ok(())
    }
    #[cfg(not(unix))]
    {
        use std::path::Component;

        #[cfg(windows)]
        {
            use std::os::windows::ffi::OsStrExt;
            if path.as_os_str().encode_wide().any(|unit| unit == 0) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("{name} is not lexically canonical"),
                ));
            }
        }
        let mut normalized = PathBuf::new();
        for component in path.components() {
            match component {
                Component::Prefix(prefix) => normalized.push(prefix.as_os_str()),
                Component::RootDir => normalized.push(std::path::MAIN_SEPARATOR_STR),
                Component::Normal(component) => normalized.push(component),
                Component::CurDir | Component::ParentDir => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!("{name} is not lexically canonical"),
                    ));
                }
            }
        }
        if normalized.as_os_str() != path.as_os_str() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{name} is not lexically canonical"),
            ));
        }
        Ok(())
    }
}

// Reject NUL bytes, trailing slashes, empty segments (`//`), `.`, and `..`
// purely from raw Unix path bytes without touching the filesystem.
#[cfg(unix)]
fn is_lexically_canonical_unix_bytes(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes == b"/" {
        return true;
    }
    if bytes.contains(&0) || bytes.ends_with(b"/") {
        return false;
    }
    let body = bytes.strip_prefix(b"/").unwrap_or(bytes);
    !body
        .split(|&byte| byte == b'/')
        .any(|component| component.is_empty() || component == b"." || component == b"..")
}

pub(crate) fn require_regular_file(path: &Path, name: &str) -> io::Result<()> {
    let metadata = std::fs::metadata(path).map_err(|error| {
        io::Error::new(
            error.kind(),
            format!("cannot inspect {name} as a regular file: {error}"),
        )
    })?;
    if !metadata.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{name} is not a regular file"),
        ));
    }
    Ok(())
}

/// A controlled root may be reserved before its directory is created.
pub fn canonicalize_exclusion_root(root: &Path) -> io::Result<Option<PathBuf>> {
    match root.canonicalize() {
        Ok(canonical) => Ok(Some(canonical)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(io::Error::new(
            error.kind(),
            format!(
                "cannot resolve package-controlled root {}: {error}",
                root.display()
            ),
        )),
    }
}

pub(crate) fn require_outside_roots(
    path: &Path,
    roots: &[impl AsRef<Path>],
    name: &str,
) -> io::Result<()> {
    for root in roots {
        let root = root.as_ref();
        require_absolute(root, "package-controlled root")?;
        require_lexically_canonical_bounded_path(root, "package-controlled root")?;
        let canonical_root = canonicalize_exclusion_root(root)?;
        if path.starts_with(root)
            || canonical_root
                .as_ref()
                .is_some_and(|canonical| path.starts_with(canonical))
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "{name} is inside package-controlled root {}",
                    root.display()
                ),
            ));
        }
    }
    Ok(())
}

fn path_encoding_length(path: &Path) -> usize {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        path.as_os_str().as_bytes().len()
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        path.as_os_str().encode_wide().count().saturating_mul(2)
    }
    #[cfg(not(any(unix, windows)))]
    {
        path.as_os_str().to_string_lossy().len()
    }
}
