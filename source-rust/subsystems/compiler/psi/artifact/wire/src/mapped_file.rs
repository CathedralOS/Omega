//! Zero-copy read-only OS file mapping for Format 332 Psi artifacts.
//! Maps regular files directly into the process address space (`CreateFileMappingW` +
//! `MapViewOfFile` on Windows, `mmap(PROT_READ, MAP_PRIVATE)` on Unix) so callers
//! can verify BLAKE3 commitments, read Section 6 proof ledgers, and decode packed
//! semantic tables without heap-copying the file first.

use std::fs::File;
use std::io::{Error, ErrorKind, Result};
use std::ops::Deref;
use std::path::Path;
use std::ptr::NonNull;

/// Immutable OS-backed read-only view over a regular `.psi` file on disk.
pub struct MappedPsiFile {
    start: NonNull<u8>,
    length: usize,
    // Kept open until after `Drop::drop` unmaps the view.
    _file: File,
}

// SAFETY: the mapping is strictly read-only (`PAGE_READONLY` / `PROT_READ`) and
// uniquely owned by this handle until `Drop::drop` releases it.
unsafe impl Send for MappedPsiFile {}
unsafe impl Sync for MappedPsiFile {}

impl MappedPsiFile {
    /// Opens and read-only maps a non-empty regular file.
    pub fn open(path: &Path) -> Result<Self> {
        Self::open_within(path, None)
    }

    /// Opens and read-only maps a non-empty regular file, enforcing `max_bytes`
    /// before creating the OS mapping.
    pub fn open_within(path: &Path, max_bytes: Option<u64>) -> Result<Self> {
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(Error::new(
                ErrorKind::InvalidInput,
                "saved Psi path must name a regular file",
            ));
        }
        let file_size_bytes = metadata.len();
        if let Some(limit) = max_bytes
            && file_size_bytes > limit
        {
            return Err(Error::new(
                ErrorKind::FileTooLarge,
                format!("saved Psi exceeds the host input limit of {limit} bytes"),
            ));
        }
        if file_size_bytes == 0 {
            return Err(Error::new(
                ErrorKind::InvalidData,
                "saved Psi file is empty",
            ));
        }
        let length = usize::try_from(file_size_bytes)
            .ok()
            .filter(|&size| size <= isize::MAX as usize)
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::FileTooLarge,
                    "saved Psi file exceeds host address space",
                )
            })?;
        let start = map_readonly(&file, length)?;
        Ok(Self {
            start,
            length,
            _file: file,
        })
    }

    /// Borrows the complete mapped file bytes without copying.
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: `start` points to `length` readable bytes valid until `Drop::drop`.
        unsafe { std::slice::from_raw_parts(self.start.as_ptr(), self.length) }
    }

    pub const fn len(&self) -> usize {
        self.length
    }

    pub const fn is_empty(&self) -> bool {
        self.length == 0
    }
}

impl Deref for MappedPsiFile {
    type Target = [u8];

    fn deref(&self) -> &Self::Target {
        self.as_bytes()
    }
}

impl AsRef<[u8]> for MappedPsiFile {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl std::fmt::Debug for MappedPsiFile {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("MappedPsiFile")
            .field("length", &self.length)
            .finish()
    }
}

#[cfg(windows)]
#[link(name = "kernel32")]
unsafe extern "system" {
    fn CreateFileMappingW(
        file_handle: *mut std::ffi::c_void,
        attributes: *mut std::ffi::c_void,
        protection: u32,
        maximum_size_high: u32,
        maximum_size_low: u32,
        name: *const u16,
    ) -> *mut std::ffi::c_void;
    fn MapViewOfFile(
        mapping_handle: *mut std::ffi::c_void,
        desired_access: u32,
        file_offset_high: u32,
        file_offset_low: u32,
        bytes_to_map: usize,
    ) -> *mut std::ffi::c_void;
    fn UnmapViewOfFile(base_address: *const std::ffi::c_void) -> i32;
    fn CloseHandle(handle: *mut std::ffi::c_void) -> i32;
}

#[cfg(windows)]
fn map_readonly(file: &File, length: usize) -> Result<NonNull<u8>> {
    use std::os::windows::io::AsRawHandle;

    const PAGE_READONLY: u32 = 0x02;
    const FILE_MAP_READ: u32 = 0x04;

    // SAFETY: `file.as_raw_handle()` is a valid open file handle; passing zero
    // maximum sizes maps the full existing file size read-only.
    let mapping = unsafe {
        CreateFileMappingW(
            file.as_raw_handle(),
            std::ptr::null_mut(),
            PAGE_READONLY,
            0,
            0,
            std::ptr::null(),
        )
    };
    if mapping.is_null() {
        return Err(Error::last_os_error());
    }
    // SAFETY: `mapping` is a valid read-only section object and `length` fits the file.
    let view = unsafe { MapViewOfFile(mapping, FILE_MAP_READ, 0, 0, length) };
    let map_error = if view.is_null() {
        Some(Error::last_os_error())
    } else {
        None
    };
    // SAFETY: closing the section handle after `MapViewOfFile` keeps the view alive
    // until `UnmapViewOfFile`.
    unsafe {
        CloseHandle(mapping);
    }
    if let Some(error) = map_error {
        return Err(error);
    }
    NonNull::new(view.cast())
        .ok_or_else(|| Error::other("MapViewOfFile returned a null base address"))
}

#[cfg(unix)]
fn map_readonly(file: &File, length: usize) -> Result<NonNull<u8>> {
    use std::os::unix::io::AsRawFd;

    // SAFETY: `file.as_raw_fd()` is an open regular file descriptor; `PROT_READ`
    // and `MAP_PRIVATE` create a private read-only view of `length` bytes.
    let address = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            length,
            libc::PROT_READ,
            libc::MAP_PRIVATE,
            file.as_raw_fd(),
            0,
        )
    };
    if address == libc::MAP_FAILED {
        return Err(Error::last_os_error());
    }
    if address.is_null() {
        // SAFETY: release an unusable mapping at address zero.
        unsafe {
            libc::munmap(address, length);
        }
        return Err(Error::other("mmap returned a null base address"));
    }
    NonNull::new(address.cast()).ok_or_else(|| Error::other("mmap returned a null base address"))
}

impl Drop for MappedPsiFile {
    fn drop(&mut self) {
        // SAFETY: all borrows of `self.as_bytes()` have ended and this handle is
        // the sole owner of the mapped view.
        unsafe {
            #[cfg(windows)]
            {
                let _ = UnmapViewOfFile(self.start.as_ptr().cast());
            }
            #[cfg(unix)]
            {
                let _ = libc::munmap(self.start.as_ptr().cast(), self.length);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::MappedPsiFile;
    use std::io::ErrorKind;

    #[test]
    fn maps_regular_files_enforces_limits_and_rejects_empty_or_directory() {
        let directory =
            std::env::temp_dir().join(format!("omega-mapped-psi-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&directory);
        let sample_path = directory.join("sample.psi");
        let empty_path = directory.join("empty.psi");
        let payload = b"PSIART\0\0zero-copy-mmap-payload";
        std::fs::write(&sample_path, payload).unwrap();
        std::fs::write(&empty_path, b"").unwrap();

        let mapped = MappedPsiFile::open(&sample_path).unwrap();
        assert_eq!(mapped.as_bytes(), payload);
        assert_eq!(mapped.len(), payload.len());
        assert!(!mapped.is_empty());
        drop(mapped);

        let exact = MappedPsiFile::open_within(&sample_path, Some(payload.len() as u64)).unwrap();
        assert_eq!(&*exact, payload);
        drop(exact);

        let oversized =
            MappedPsiFile::open_within(&sample_path, Some((payload.len() - 1) as u64)).unwrap_err();
        assert_eq!(oversized.kind(), ErrorKind::FileTooLarge);

        let empty = MappedPsiFile::open(&empty_path).unwrap_err();
        assert_eq!(empty.kind(), ErrorKind::InvalidData);

        let dir_err = MappedPsiFile::open(&directory).unwrap_err();
        assert!(matches!(
            dir_err.kind(),
            ErrorKind::InvalidInput | ErrorKind::PermissionDenied
        ));

        let _ = std::fs::remove_file(&sample_path);
        let _ = std::fs::remove_file(&empty_path);
        let _ = std::fs::remove_dir(&directory);
    }
}
