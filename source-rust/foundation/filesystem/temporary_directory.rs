// Private per-invocation scratch directory (`TemporaryDirectory`) under the
// host temporary root, named `omega-<purpose>-<pid>-<seq>` so kept or
// interrupted directories are attributable to the operation that created them.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_DIRECTORY: AtomicU64 = AtomicU64::new(0);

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
    keep: bool,
}

impl TemporaryDirectory {
    pub fn create(purpose: &str, keep: bool) -> io::Result<Self> {
        let mut directory_builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut directory_builder, 0o700);
        let temporary_root = std::env::temp_dir();
        let mut candidate_name = String::with_capacity(purpose.len() + 39);
        candidate_name.push_str("omega-");
        candidate_name.push_str(purpose);
        candidate_name.push('-');
        push_u64_decimal(&mut candidate_name, u64::from(std::process::id()));
        candidate_name.push('-');
        let prefix_length = candidate_name.len();
        loop {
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

#[cfg(all(test, unix))]
mod tests {
    use super::TemporaryDirectory;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn invocation_scratch_is_private_until_it_is_removed() {
        let scratch = TemporaryDirectory::create("private", false).unwrap();
        let path = scratch.path().to_owned();
        let name = path.file_name().unwrap().to_str().unwrap();
        let expected_prefix = format!("omega-private-{}-", std::process::id());
        assert!(name.starts_with(&expected_prefix));
        assert!(
            name[expected_prefix.len()..]
                .bytes()
                .all(|byte| byte.is_ascii_digit())
        );
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o077, 0);
        std::fs::write(path.join("entry"), b"scratch").unwrap();
        drop(scratch);
        assert!(!path.exists());
    }
}
