// Capability-relative lock-file creation and reopening for `filesystem`,
// avoiding symlink following, truncation, and the Darwin APFS `openat` race.

use crate::capability::fs::{
    Dir as CapabilityDirectory, File as CapabilityFile, FollowSymlinks, OpenOptions,
};
use std::{io, path::Path};

// Why split `create_new(true)` from a fallback non-creating `open_with` instead
// of a single `create(true)` call? On Darwin 24.6 with APFS, when two processes
// race to create the same filename via `openat` relative to a directory
// descriptor, the loser fails with `ENOENT` roughly 50% of the time instead of
// opening the winner's file (the kernel recovers from lost creation races for
// path-based `open`, but not for directory-descriptor `openat`). Attempting an
// exclusive create (`O_CREAT | O_EXCL`) first either creates the file or
// returns `AlreadyExists`; the second `open_with` (without `O_CREAT` and with
// `FollowSymlinks::No`) then opens the winner's regular file or rejects a
// symlink at that name.
const MAXIMUM_OPEN_ATTEMPTS: usize = 8;

pub fn open_or_create_lock_file(
    directory: &CapabilityDirectory,
    name: impl AsRef<Path>,
) -> io::Result<CapabilityFile> {
    let name = name.as_ref();
    let mut create = OpenOptions::new();
    create
        .read(true)
        .write(true)
        .create_new(true)
        .follow(FollowSymlinks::No);
    #[cfg(unix)]
    create.mode(0o600);
    let mut existing = OpenOptions::new();
    existing
        .read(true)
        .write(true)
        .nonblock(true)
        .follow(FollowSymlinks::No);
    for _ in 0..MAXIMUM_OPEN_ATTEMPTS {
        match directory.open_with(name, &create) {
            Ok(file) => return Ok(file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
        match directory.open_with(name, &existing) {
            Ok(file) => {
                if !file.metadata()?.is_file() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "lock file must be a regular file",
                    ));
                }
                return Ok(file);
            }
            // Retry if a peer unlinked the lock file between `AlreadyExists` and reopen.
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        "lock file disappeared during open retry",
    ))
}

#[cfg(all(test, unix))]
mod tests {
    use super::open_or_create_lock_file;
    use crate::capability::ambient_authority;
    use crate::capability::fs::Dir;
    use crate::temporary_directory::TemporaryDirectory;
    use std::ffi::CString;
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::symlink;

    #[test]
    fn open_or_create_lock_file_reopens_regular_files_and_refuses_symlinks_and_fifos() {
        let directory = TemporaryDirectory::create("lock-file-nofollow", false).unwrap();
        let capability_directory =
            Dir::open_ambient_dir(directory.path(), ambient_authority()).unwrap();

        let first = open_or_create_lock_file(&capability_directory, "state.lock").unwrap();
        let second = open_or_create_lock_file(&capability_directory, "state.lock").unwrap();
        assert!(
            first
                .metadata()
                .unwrap()
                .same_identity(&second.metadata().unwrap())
        );

        let victim = directory.path().join("victim.txt");
        std::fs::write(&victim, b"untouched").unwrap();
        symlink(&victim, directory.path().join("link.lock")).unwrap();
        assert!(open_or_create_lock_file(&capability_directory, "link.lock").is_err());
        assert_eq!(std::fs::read(&victim).unwrap(), b"untouched");

        let fifo = directory.path().join("fifo.lock");
        let fifo_c_string = CString::new(fifo.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo_c_string.as_ptr(), 0o600) }, 0);
        assert_eq!(
            open_or_create_lock_file(&capability_directory, "fifo.lock")
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidInput
        );

        std::fs::create_dir(directory.path().join("dir.lock")).unwrap();
        assert!(open_or_create_lock_file(&capability_directory, "dir.lock").is_err());
    }
}
