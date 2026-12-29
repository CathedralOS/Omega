//! Private staging-file creation and installation for emitted native images.
//!
//! Unix emitters map a private staging file directly (`MappedImage`) and
//! install it by atomic rename. Anonymous RAM-backed images (all PE emissions
//! and all Windows emissions) avoid NTFS section-lock contention during
//! parallel BLAKE3 hashing and write once sequentially into a private staging
//! file before atomic rename. Failed attempts unlink the temporary file.
#[cfg(unix)]
use diagnostics::{Diagnostic, NativeRefusalKind};
#[cfg(unix)]
use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
thread_local! {
    static DIRECTORY: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
}

/// The synchronous image writer runs on the calling thread. Retained builds
/// without a publication directory own a temporary image until they drop it.
#[cfg(unix)]
pub fn in_image_directory<Result>(directory: &Path, emit: impl FnOnce() -> Result) -> Result {
    struct Restore(Option<PathBuf>);
    impl Drop for Restore {
        fn drop(&mut self) {
            DIRECTORY.replace(self.0.take());
        }
    }
    let _restore = Restore(DIRECTORY.replace(Some(directory.to_owned())));
    emit()
}

/// Windows images emit in anonymous RAM and create their private staging file
/// directly in the destination's parent directory during `ImageBytes::install`.
#[cfg(not(unix))]
pub fn in_image_directory<Result>(directory: &Path, emit: impl FnOnce() -> Result) -> Result {
    let _ = directory;
    emit()
}

#[cfg(unix)]
fn failure(error: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::error(format!("cannot map native image: {error}"))
        .with_refusal_kind(NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

#[derive(Debug)]
struct Temporary(PathBuf);

impl Drop for Temporary {
    fn drop(&mut self) {
        if !self.0.as_os_str().is_empty() {
            let _ = std::fs::remove_file(&self.0);
        }
    }
}

fn create(directory: &Path, read_access: bool) -> io::Result<(File, Temporary)> {
    static SEQUENCE: AtomicU64 = AtomicU64::new(0);
    let mut options = OpenOptions::new();
    options.read(read_access).write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // No second writer or replacement during emission.
        options.share_mode(1);
    }
    for _ in 0..1024 {
        let sequence = SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let path = directory.join(format!(
            ".omega-image-{}-{sequence}.tmp",
            std::process::id()
        ));
        match options.open(&path) {
            Ok(file) => return Ok((file, Temporary(path))),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
    Err(io::ErrorKind::AlreadyExists.into())
}

/// Write a complete RAM-backed image sequentially into a private staging file
/// in `destination`'s parent directory, close the handle, and atomically rename
/// it over `destination`.
pub(crate) fn install_ram_bytes(
    bytes: &[u8],
    destination: &Path,
    executable: bool,
) -> io::Result<()> {
    if destination
        .symlink_metadata()
        .is_ok_and(|metadata| metadata.is_dir())
    {
        return Err(io::Error::other("installation destination is a directory"));
    }
    let staging_directory = match destination.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        Some(_) | None => Path::new("."),
    };
    let (mut file, mut temporary) = create(staging_directory, false)?;
    file.write_all(bytes)?;
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(std::fs::Permissions::from_mode(0o755))?;
    }
    #[cfg(windows)]
    let _ = executable;
    drop(file);
    std::fs::rename(&temporary.0, destination)?;
    temporary.0.clear();
    Ok(())
}

#[cfg(unix)]
#[derive(Debug)]
pub(crate) struct MappedImage {
    // Declaration order releases the view and file before deletion.
    view: platform::View,
    file: File,
    temporary: Temporary,
}

#[cfg(unix)]
impl MappedImage {
    pub(crate) fn new(length: usize) -> Result<Self, Diagnostic> {
        if length == 0 || length > isize::MAX as usize {
            return Err(failure("invalid image length"));
        }
        let directory = DIRECTORY
            .with_borrow(|path| path.clone())
            .unwrap_or_else(std::env::temp_dir);
        let (file, temporary) = create(&directory, true).map_err(failure)?;
        // Arm cleanup before any operation that can fail.
        let view = match platform::View::map(&file, length) {
            Ok(view) => view,
            Err(error) => {
                drop(file);
                return Err(failure(error));
            }
        };
        Ok(Self {
            view,
            file,
            temporary,
        })
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        self.view.bytes()
    }

    pub(crate) fn bytes_mut(&mut self) -> &mut [u8] {
        self.view.bytes_mut()
    }

    pub(crate) fn install(self, destination: &Path, executable: bool) -> io::Result<()> {
        if executable {
            use std::os::unix::fs::PermissionsExt;
            self.file
                .set_permissions(std::fs::Permissions::from_mode(0o755))?;
        }
        #[cfg(target_os = "macos")]
        {
            self.view.flush()?;
            drop(self.view);
            self.file.sync_all()?;
        }
        #[cfg(not(target_os = "macos"))]
        drop(self.view);
        drop(self.file);
        std::fs::rename(&self.temporary.0, destination)?;
        let mut temporary = self.temporary;
        temporary.0.clear();
        Ok(())
    }
}

#[cfg(unix)]
#[allow(unsafe_code)]
mod platform {
    use super::*;
    use std::ptr::NonNull;

    #[derive(Debug)]
    pub(super) struct View {
        start: NonNull<u8>,
        length: usize,
    }

    // SAFETY: this view owns its mapping. No file or mapping handles are
    // exposed. Only an exclusive borrow permits writes or unmapping.
    unsafe impl Send for View {}
    unsafe impl Sync for View {}

    impl View {
        pub(super) fn map(file: &File, length: usize) -> io::Result<Self> {
            #[cfg(target_os = "macos")]
            system::reserve(file, length)?;
            file.set_len(length as u64)?;
            let start = system::map(file, length)?;
            Ok(Self { start, length })
        }

        pub(super) fn bytes(&self) -> &[u8] {
            // SAFETY: the new file is zero-filled, sized before mapping and
            // remains private until this view is destroyed.
            unsafe { std::slice::from_raw_parts(self.start.as_ptr(), self.length) }
        }

        pub(super) fn bytes_mut(&mut self) -> &mut [u8] {
            // SAFETY: length was checked at creation. An exclusive borrow
            // prevents aliases, and the OS mapping permits writes.
            unsafe { std::slice::from_raw_parts_mut(self.start.as_ptr(), self.length) }
        }
    }

    mod system {
        use super::*;
        use std::os::fd::AsRawFd;

        #[cfg(target_os = "macos")]
        pub(super) fn reserve(file: &File, length: usize) -> io::Result<()> {
            // Reserve blocks on the empty file before setting its logical
            // extent. An out-of-space error during a shared write can signal
            // SIGBUS instead of returning a recoverable I/O error.
            let mut request = libc::fstore_t {
                fst_flags: libc::F_ALLOCATEALL,
                fst_posmode: libc::F_PEOFPOSMODE,
                fst_offset: 0,
                fst_length: length as libc::off_t,
                fst_bytesalloc: 0,
            };
            // SAFETY: the live descriptor and mutable request remain valid
            // until fcntl has returned its allocation result.
            if unsafe { libc::fcntl(file.as_raw_fd(), libc::F_PREALLOCATE, &mut request) } == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        }

        pub(super) fn map(file: &File, length: usize) -> io::Result<NonNull<u8>> {
            // SAFETY: the new file descriptor is valid for the full extent.
            unsafe {
                #[cfg(target_os = "linux")]
                {
                    let status = libc::posix_fallocate(file.as_raw_fd(), 0, length as libc::off_t);
                    if status != 0 {
                        return Err(io::Error::from_raw_os_error(status));
                    }
                }
                let address = libc::mmap(
                    std::ptr::null_mut(),
                    length,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED,
                    file.as_raw_fd(),
                    0,
                );
                if address == libc::MAP_FAILED {
                    return Err(io::Error::last_os_error());
                }
                NonNull::new(address.cast()).ok_or_else(|| {
                    libc::munmap(address, length);
                    io::Error::other("null image mapping")
                })
            }
        }
        #[cfg(target_os = "macos")]
        impl View {
            pub(in super::super) fn flush(&self) -> io::Result<()> {
                // Darwin can kill a freshly signed executable if its writable
                // pages remain resident. Invalidate them at the final flush so
                // execution faults in the finished file for signature checks.
                let flags = libc::MS_SYNC | libc::MS_INVALIDATE;
                // SAFETY: the entire shared mapping remains alive.
                if unsafe { libc::msync(self.start.as_ptr().cast(), self.length, flags) } != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            }
        }
        impl Drop for View {
            fn drop(&mut self) {
                // SAFETY: unique owner, original extent, exactly one unmap.
                unsafe {
                    libc::munmap(self.start.as_ptr().cast(), self.length);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::OutputBuffer;

    fn directory() -> PathBuf {
        static TEST: AtomicU64 = AtomicU64::new(0);
        let name = format!(
            "omega-mapped-test-{}-{}",
            std::process::id(),
            TEST.fetch_add(1, Ordering::Relaxed)
        );
        let directory = std::env::temp_dir().join(name);
        std::fs::create_dir(&directory).unwrap();
        directory
    }

    #[test]
    fn publication_installs_the_writers_file_after_the_last_reader() {
        let directory = directory();
        let path = directory.join("program");
        std::fs::write(&path, b"prior").unwrap();
        let mut output =
            in_image_directory(&directory, || OutputBuffer::with_exact_capacity(8193)).unwrap();
        let start = output.as_bytes().as_ptr();
        output.write_bytes(b"first");
        output.pad_to(8192);
        output.write_u8(37);
        output.write_at(4094, b"fixup").unwrap();
        let bytes = output.into_image_bytes().unwrap();
        assert_eq!(start, bytes.as_ptr());
        assert_eq!(bytes.slice(4094..4099).as_slice(), b"fixup");
        assert!(bytes.clone().install(&path, true).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"prior");
        #[cfg(unix)]
        let inode = {
            use std::os::unix::fs::MetadataExt;
            std::fs::read_dir(&directory)
                .unwrap()
                .map(Result::unwrap)
                .find(|entry| entry.path() != path)
                .unwrap()
                .metadata()
                .unwrap()
                .ino()
        };
        bytes.install(&path, true).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let metadata = std::fs::metadata(&path).unwrap();
            assert_eq!(metadata.ino(), inode);
            assert_eq!(metadata.mode() & 0o777, 0o755);
        }
        let installed = std::fs::read(&path).unwrap();
        assert_eq!(installed.len(), 8193);
        assert_eq!(&installed[..5], b"first");
        assert!(installed[5..4094].iter().all(|byte| *byte == 0));
        assert_eq!(&installed[4094..4099], b"fixup");
        assert_eq!(installed[8192], 37);
        std::fs::remove_file(path).unwrap();
        std::fs::remove_dir(directory).unwrap();
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn installed_signed_image_can_be_executed_immediately() {
        use std::io::Read;
        use std::process::{Command, Stdio};
        let directory = directory();
        let path = directory.join("signed");
        let mut signed = File::open(std::env::current_exe().unwrap()).unwrap();
        let length = usize::try_from(signed.metadata().unwrap().len()).unwrap();
        let mut image =
            in_image_directory(&directory, || OutputBuffer::with_zeroed(length)).unwrap();
        signed.read_exact(image.as_mut_bytes()).unwrap();
        image
            .into_image_bytes()
            .unwrap()
            .install(&path, true)
            .unwrap();
        // Listing the harness avoids recursively running this test.
        let result = Command::new(&path)
            .arg("--list")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .status();
        std::fs::remove_file(path).unwrap();
        std::fs::remove_dir(directory).unwrap();
        assert!(result.unwrap().success());
    }

    #[test]
    fn incomplete_writes_and_failed_installs_leave_no_staging_files() {
        let directory = directory();
        in_image_directory(&directory, || {
            assert!(OutputBuffer::with_zeroed(0).is_err());
            assert!(
                OutputBuffer::with_exact_capacity(16)
                    .unwrap()
                    .into_image_bytes()
                    .is_err()
            );
            let bytes = OutputBuffer::with_zeroed(16)
                .unwrap()
                .into_image_bytes()
                .unwrap();
            assert!(bytes.install(&directory, true).is_err());
        });
        std::fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn ram_backed_output_buffer_installs_atomically_and_verifies_commitment() {
        let directory = directory();
        let path = directory.join("ram-program.exe");
        std::fs::write(&path, b"prior").unwrap();
        let total_size = 200_000usize;
        let mut output = OutputBuffer::with_ram_capacity(total_size, 0).unwrap();
        let start = output.as_bytes().as_ptr();
        output.write_bytes(b"MZ-header");
        output.pad_to(4096);
        let payload: Vec<u8> = (0..(total_size - 4096))
            .map(|index| ((index.wrapping_mul(131) ^ (index >> 7)) & 0xff) as u8)
            .collect();
        output.write_bytes(&payload);
        let bytes = output.into_image_bytes().unwrap();
        assert_eq!(start, bytes.as_ptr());
        assert!(bytes.clone().install(&path, true).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"prior");

        let commitment = bytes.install(&path, true).unwrap();
        commitment.verify(&path).unwrap();

        let installed = std::fs::read(&path).unwrap();
        assert_eq!(installed.len(), total_size);
        assert_eq!(&installed[..9], b"MZ-header");
        assert!(installed[9..4096].iter().all(|&byte| byte == 0));
        assert_eq!(&installed[4096..], payload.as_slice());

        std::fs::remove_file(path).unwrap();
        std::fs::remove_dir(directory).unwrap();
    }
}
