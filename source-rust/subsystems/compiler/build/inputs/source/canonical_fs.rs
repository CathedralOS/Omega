// Enforces canonical Unix permission modes, portable symlink target byte ceilings, and metadata row limits for physical `Source` tree walkers.

#[cfg(unix)]
use std::path::Path;

#[cfg(unix)]
pub(crate) fn require_canonical_mode(
    path: &Path,
    metadata: &std::fs::Metadata,
    expected: u32,
) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    let mode = metadata.permissions().mode() & 0o777;
    if mode == expected {
        Ok(())
    } else {
        Err(format!(
            "physical Source directory {} has noncanonical mode {mode:#o}; expected {expected:#o}",
            path.display()
        ))
    }
}

// On Unix, physical `Source` files must carry exact `0o444` (non-executable) or `0o555`
// (executable) so widened host permissions cannot impersonate a sealed canonical tree;
// non-Unix hosts expose no POSIX mode surface and always report non-executable.
#[cfg(unix)]
pub(crate) const CANONICAL_FILE_MODE: u32 = 0o444;
#[cfg(unix)]
pub(crate) const CANONICAL_EXECUTABLE_FILE_MODE: u32 = 0o555;

pub(crate) fn canonical_file_executable(
    path: &std::path::Path,
    metadata: &std::fs::Metadata,
) -> Result<bool, String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        match metadata.permissions().mode() & 0o777 {
            CANONICAL_FILE_MODE => Ok(false),
            CANONICAL_EXECUTABLE_FILE_MODE => Ok(true),
            mode => Err(format!(
                "physical Source file {} has noncanonical mode {mode:#o}",
                path.display()
            )),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (path, metadata);
        Ok(false)
    }
}

pub(crate) fn canonical_symlink_target(
    path: &std::path::Path,
    aggregate_content_bytes: &mut u64,
    ceiling: u64,
) -> Result<(Vec<u8>, u64), String> {
    let target = std::fs::read_link(path).map_err(|error| {
        format!(
            "could not read canonical Source symlink {}: {error}",
            path.display()
        )
    })?;
    let target = os_str_bytes(target.as_os_str())?;
    let target_length = u64::try_from(target.len())
        .map_err(|_| "canonical Source symlink target length exceeds u64".to_owned())?;
    *aggregate_content_bytes = aggregate_content_bytes
        .checked_add(target_length)
        .filter(|total| *total <= ceiling)
        .ok_or_else(|| format!("Source content exceeds the {ceiling}-byte limit"))?;
    Ok((target, target_length))
}

#[cfg(unix)]
pub(crate) fn os_str_bytes(value: &std::ffi::OsStr) -> Result<Vec<u8>, String> {
    use std::os::unix::ffi::OsStrExt;
    Ok(value.as_bytes().to_vec())
}

#[cfg(not(unix))]
pub(crate) fn os_str_bytes(value: &std::ffi::OsStr) -> Result<Vec<u8>, String> {
    value
        .to_str()
        .map(|value| value.as_bytes().to_vec())
        .ok_or_else(|| "physical Source path is not portable UTF-8".to_owned())
}

// Checked arithmetic prevents `rows + stack + 1` overflow from silently bypassing the ceiling.
pub(crate) fn check_metadata_row_ceiling(rows: usize, stack: usize) -> Result<(), String> {
    if rows
        .checked_add(stack)
        .and_then(|count| count.checked_add(1))
        .is_none_or(|count| {
            count > build_consent::filesystem_authority::CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT
        })
    {
        return Err(format!(
            "Source metadata exceeds the {}-entry limit",
            build_consent::filesystem_authority::CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT
        ));
    }
    Ok(())
}
