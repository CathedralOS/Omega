// Private per-invocation scratch directories (`TemporaryDirectory`) under the
// host temporary root for `filesystem`, named `omega-<purpose>-<pid>-<seq>`.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const MAXIMUM_CREATE_ATTEMPTS: usize = 1024;
static NEXT_DIRECTORY: AtomicU64 = AtomicU64::new(0);

fn validate_purpose(purpose: &str) -> io::Result<()> {
    if purpose.is_empty()
        || purpose.contains("..")
        || purpose
            .bytes()
            .any(|byte| matches!(byte, b'/' | b'\\' | b'\0' | b':'))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "temporary directory purpose must be a single path-safe label",
        ));
    }
    Ok(())
}

fn push_u64_decimal(output: &mut String, mut value: u64) {
    let mut digits = [0_u8; 20];
    let mut start = digits.len();
    loop {
        start -= 1;
        digits[start] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    let slice = std::str::from_utf8(&digits[start..]).expect("ASCII decimal digits");
    output.push_str(slice);
}

pub struct TemporaryDirectory {
    path: PathBuf,
    keep: bool, // When true, `Drop` leaves the directory on disk for post-mortem inspection.
}

impl TemporaryDirectory {
    pub fn create(purpose: &str, keep: bool) -> io::Result<Self> {
        validate_purpose(purpose)?;
        let directory_builder = &mut std::fs::DirBuilder::new();
        // Restrict scratch directories to the owning user on Unix.
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(directory_builder, 0o700);
        let temporary_root = std::env::temp_dir();
        let mut candidate_name = String::with_capacity(purpose.len() + 39);
        candidate_name.push_str("omega-");
        candidate_name.push_str(purpose);
        candidate_name.push('-');
        push_u64_decimal(&mut candidate_name, u64::from(std::process::id()));
        candidate_name.push('-');
        let prefix_length = candidate_name.len();
        // Advance the sequence counter on `AlreadyExists` so leftover kept
        // directories from an earlier process that reused this PID do not fail creation.
        for _ in 0..MAXIMUM_CREATE_ATTEMPTS {
            let candidate_sequence = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
            candidate_name.truncate(prefix_length);
            push_u64_decimal(&mut candidate_name, candidate_sequence);
            let candidate_path = temporary_root.join(&candidate_name);
            match directory_builder.create(&candidate_path) {
                Ok(()) => {
                    return Ok(Self {
                        path: candidate_path,
                        keep,
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "temporary directory name space exhausted",
        ))
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        if !self.keep {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::TemporaryDirectory;
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn invocation_scratch_is_removed_without_affecting_another_invocation() {
        let scratch = TemporaryDirectory::create("private", false).unwrap();
        let other = TemporaryDirectory::create("private", false).unwrap();
        let path = scratch.path().to_owned();
        assert_ne!(path, other.path());
        let name = path.file_name().unwrap().to_str().unwrap();
        let expected_prefix = format!("omega-private-{}-", std::process::id());
        assert!(name.starts_with(&expected_prefix));
        assert!(
            name[expected_prefix.len()..]
                .bytes()
                .all(|byte| byte.is_ascii_digit())
        );
        #[cfg(unix)]
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o077, 0);
        std::fs::write(path.join("entry"), b"scratch").unwrap();
        std::fs::write(other.path().join("entry"), b"other").unwrap();
        drop(scratch);
        assert!(!path.try_exists().unwrap());
        assert_eq!(std::fs::read(other.path().join("entry")).unwrap(), b"other");
    }

    #[test]
    fn create_rejects_empty_and_path_traversal_purposes() {
        for bad_purpose in [
            "",
            "../escape",
            "sub/dir",
            "sub\\dir",
            "bad\0name",
            "C:drive",
        ] {
            let error = TemporaryDirectory::create(bad_purpose, false)
                .err()
                .expect("invalid purpose must be rejected");
            assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput);
        }
    }
}
