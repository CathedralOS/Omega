// File-backed shared memory mappings (`SharedBacking`) that expose identical
// physical pages to both the host interpreter and the isolated provider worker.

use std::fs::{File, OpenOptions};
use std::io;
use std::path::Path;

#[cfg(unix)]
mod unix {
    use std::{fs::File, io, os::fd::AsRawFd, ptr::NonNull};

    pub(super) struct Mapping {
        address: NonNull<u8>,
        extent: usize,
    }
    impl Mapping {
        pub(super) fn new(file: &File, extent: usize) -> io::Result<Self> {
            let raw = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    extent,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED,
                    file.as_raw_fd(),
                    0,
                )
            };
            if raw == libc::MAP_FAILED {
                return Err(io::Error::last_os_error());
            }
            let Some(address) = NonNull::new(raw.cast()) else {
                unsafe {
                    libc::munmap(raw, extent);
                }
                return Err(io::Error::other(
                    "native backing mapped at the null address",
                ));
            };
            Ok(Self { address, extent })
        }
        pub(super) fn address(&self) -> NonNull<u8> {
            self.address
        }
    }
    impl Drop for Mapping {
        fn drop(&mut self) {
            unsafe {
                libc::munmap(self.address.as_ptr().cast(), self.extent);
            }
        }
    }
}

#[cfg(windows)]
mod windows {
    use std::{
        fs::File,
        io,
        os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle},
        ptr::NonNull,
    };
    use windows_sys::Win32::System::Memory::{
        CreateFileMappingW, FILE_MAP_READ, FILE_MAP_WRITE, MEMORY_MAPPED_VIEW_ADDRESS,
        MapViewOfFile, PAGE_READWRITE, UnmapViewOfFile,
    };

    pub(super) struct Mapping {
        address: NonNull<u8>,
        _object: OwnedHandle,
    }
    impl Mapping {
        pub(super) fn new(file: &File, extent: usize) -> io::Result<Self> {
            let handle = unsafe {
                CreateFileMappingW(
                    file.as_raw_handle(),
                    std::ptr::null(),
                    PAGE_READWRITE,
                    0,
                    0,
                    std::ptr::null(),
                )
            };
            if handle.is_null() {
                return Err(io::Error::last_os_error());
            }
            let object = unsafe { OwnedHandle::from_raw_handle(handle) };
            let view = unsafe {
                MapViewOfFile(
                    object.as_raw_handle(),
                    FILE_MAP_READ | FILE_MAP_WRITE,
                    0,
                    0,
                    extent,
                )
            };
            let address = NonNull::new(view.Value.cast()).ok_or_else(io::Error::last_os_error)?;
            Ok(Self {
                address,
                _object: object,
            })
        }
        pub(super) fn address(&self) -> NonNull<u8> {
            self.address
        }
    }
    impl Drop for Mapping {
        fn drop(&mut self) {
            unsafe {
                UnmapViewOfFile(MEMORY_MAPPED_VIEW_ADDRESS {
                    Value: self.address.as_ptr().cast(),
                });
            }
        }
    }
}

#[cfg(unix)]
use unix::Mapping;
#[cfg(windows)]
use windows::Mapping;

pub(crate) struct SharedBacking {
    mapping: Mapping, // Process-local virtual mapping; unmapping does not affect peer processes.
    extent: usize, // Fixed byte size; backing files are never truncated or resized after creation.
    _file: File,   // Kept open so the underlying file object stays alive with the mapping.
}

impl SharedBacking {
    pub(crate) const fn extent(&self) -> usize {
        self.extent
    }

    pub(crate) fn create(path: &Path, extent: usize) -> io::Result<Self> {
        if extent == 0 || extent > isize::MAX as usize {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "native backing extent is empty or unaddressable",
            ));
        }
        let mut options = OpenOptions::new();
        options.read(true).write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let file = options.open(path)?;
        file.set_len(extent as u64)?;
        Self::map(file, extent)
    }

    pub(crate) fn attach(path: &Path, extent: usize) -> io::Result<Self> {
        if extent == 0 || extent > isize::MAX as usize {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "native backing differs from the admitted exact extent",
            ));
        }
        let mut options = OpenOptions::new();
        options.read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            options.custom_flags(
                windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT,
            );
        }
        let file = options.open(path)?;
        let metadata = file.metadata()?;
        #[cfg(windows)]
        {
            use std::os::windows::fs::MetadataExt;
            if metadata.file_attributes()
                & windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_REPARSE_POINT
                != 0
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "native backing must be a regular file",
                ));
            }
        }
        if !metadata.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "native backing must be a regular file",
            ));
        }
        if metadata.len() != extent as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "native backing differs from the admitted exact extent",
            ));
        }
        Self::map(file, extent)
    }

    fn map(file: File, extent: usize) -> io::Result<Self> {
        let mapping = Mapping::new(&file, extent)?;
        Ok(Self {
            mapping,
            extent,
            _file: file,
        })
    }

    pub(crate) fn pointer(
        &self,
        offset: usize,
        extent: usize,
        alignment: usize,
    ) -> io::Result<*mut u8> {
        if !alignment.is_power_of_two()
            || !offset
                .checked_add(extent)
                .is_some_and(|end| end <= self.extent)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "native backing range is outside its exact home",
            ));
        }
        let address = unsafe { self.mapping.address().as_ptr().add(offset) };
        if !(address as usize).is_multiple_of(alignment) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "native backing range has incompatible alignment",
            ));
        }
        Ok(address)
    }

    // Raw pointer copies avoid forming `&[u8]`/`&mut [u8]` over shared pages
    // that foreign C code in the worker may read or write concurrently.
    pub(crate) fn read(&self, offset: usize, output: &mut [u8]) -> io::Result<()> {
        let source = self.pointer(offset, output.len(), 1)?;
        unsafe {
            std::ptr::copy_nonoverlapping(source, output.as_mut_ptr(), output.len());
        }
        Ok(())
    }
    pub(crate) fn write(&mut self, offset: usize, input: &[u8]) -> io::Result<()> {
        let destination = self.pointer(offset, input.len(), 1)?;
        unsafe {
            std::ptr::copy_nonoverlapping(input.as_ptr(), destination, input.len());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::SharedBacking;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn attach_requires_regular_file_of_exact_extent_and_rejects_symlinks_and_pipes() {
        let temp = TemporaryDirectory::create("shared-backing-attach", false).unwrap();
        let regular = temp.path().join("home.bin");
        let mut created = SharedBacking::create(&regular, 64).unwrap();
        created.write(0, b"hello").unwrap();

        let attached = SharedBacking::attach(&regular, 64).unwrap();
        let mut observed = [0u8; 5];
        attached.read(0, &mut observed).unwrap();
        assert_eq!(&observed, b"hello");

        assert!(SharedBacking::attach(&regular, 32).is_err());
        assert!(SharedBacking::attach(temp.path(), 64).is_err());

        #[cfg(unix)]
        {
            let link = temp.path().join("home.link");
            std::os::unix::fs::symlink(&regular, &link).unwrap();
            assert!(SharedBacking::attach(&link, 64).is_err());

            let fifo = temp.path().join("home.fifo");
            let fifo_cstr = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
            let status = unsafe { libc::mkfifo(fifo_cstr.as_ptr(), 0o600) };
            assert_eq!(status, 0);
            let error = SharedBacking::attach(&fifo, 64)
                .err()
                .expect("FIFO must not attach as shared backing");
            assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
        }
    }
}
