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
    let mode = metadata.permissions().mode() & 0o7777;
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
        match metadata.permissions().mode() & 0o7777 {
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

#[cfg(all(test, unix))]
mod tests {
    use super::{
        CANONICAL_EXECUTABLE_FILE_MODE, CANONICAL_FILE_MODE, canonical_file_executable,
        require_canonical_mode,
    };
    use std::os::unix::fs::PermissionsExt;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn canonical_mode_checks_reject_special_bits_on_directories_and_files() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        let root = std::env::temp_dir().join(format!(
            "omega-canonical-fs-special-bits-{}-{unique}",
            std::process::id()
        ));
        std::fs::create_dir_all(&root).expect("create temp root");
        let dir = root.join("dir");
        std::fs::create_dir(&dir).expect("create dir");
        let ro_file = root.join("ro.omg");
        let exec_file = root.join("exec.omg");
        std::fs::write(&ro_file, b"ro").expect("write ro file");
        std::fs::write(&exec_file, b"exec").expect("write exec file");

        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o1555))
            .expect("chmod sticky dir");
        std::fs::set_permissions(&ro_file, std::fs::Permissions::from_mode(0o1444))
            .expect("chmod sticky ro file");
        std::fs::set_permissions(&exec_file, std::fs::Permissions::from_mode(0o1555))
            .expect("chmod sticky exec file");

        let dir_meta = std::fs::symlink_metadata(&dir).expect("stat sticky dir");
        let ro_meta = std::fs::symlink_metadata(&ro_file).expect("stat sticky ro");
        let exec_meta = std::fs::symlink_metadata(&exec_file).expect("stat sticky exec");

        assert!(require_canonical_mode(&dir, &dir_meta, 0o555).is_err());
        assert!(canonical_file_executable(&ro_file, &ro_meta).is_err());
        assert!(canonical_file_executable(&exec_file, &exec_meta).is_err());

        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555))
            .expect("chmod canonical dir");
        std::fs::set_permissions(
            &ro_file,
            std::fs::Permissions::from_mode(CANONICAL_FILE_MODE),
        )
        .expect("chmod canonical ro file");
        std::fs::set_permissions(
            &exec_file,
            std::fs::Permissions::from_mode(CANONICAL_EXECUTABLE_FILE_MODE),
        )
        .expect("chmod canonical exec file");

        let dir_meta = std::fs::symlink_metadata(&dir).expect("stat canonical dir");
        let ro_meta = std::fs::symlink_metadata(&ro_file).expect("stat canonical ro");
        let exec_meta = std::fs::symlink_metadata(&exec_file).expect("stat canonical exec");

        assert!(require_canonical_mode(&dir, &dir_meta, 0o555).is_ok());
        assert_eq!(canonical_file_executable(&ro_file, &ro_meta), Ok(false));
        assert_eq!(canonical_file_executable(&exec_file, &exec_meta), Ok(true));

        let _ = std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700));
        let _ = std::fs::set_permissions(&ro_file, std::fs::Permissions::from_mode(0o600));
        let _ = std::fs::set_permissions(&exec_file, std::fs::Permissions::from_mode(0o600));
        let _ = std::fs::remove_dir_all(&root);
    }
}
