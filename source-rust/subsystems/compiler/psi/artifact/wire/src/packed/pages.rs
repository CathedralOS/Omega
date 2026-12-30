//! Format 332 has inline bytes and independently compressed 1 MiB pages.
//! Use a private contiguous view for the latter so rows spanning two pages
//! require no joins. Workers expand directly into disjoint final ranges.
use crate::CodecError;
use std::ptr::NonNull;

pub(crate) struct Pages {
    start: NonNull<u8>,
    length: usize,
}

impl Pages {
    pub(super) fn new(length: usize) -> Result<Self, CodecError> {
        if length == 0 || length > isize::MAX as usize {
            return Err(super::INVALID);
        }
        let start = allocate(length).ok_or(super::INVALID)?;
        Ok(Self { start, length })
    }

    pub(super) fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: the mapping is zero-filled and owned by this exclusive borrow.
        unsafe { std::slice::from_raw_parts_mut(self.start.as_ptr(), self.length) }
    }

    pub(super) fn bytes(&self) -> &[u8] {
        // SAFETY: the mapping is live and there is no mutable borrow.
        unsafe { std::slice::from_raw_parts(self.start.as_ptr(), self.length) }
    }
}

#[cfg(windows)]
#[link(name = "kernel32")]
unsafe extern "system" {
    fn VirtualAlloc(
        address: *mut std::ffi::c_void,
        length: usize,
        allocation: u32,
        protection: u32,
    ) -> *mut std::ffi::c_void;
    fn VirtualFree(address: *mut std::ffi::c_void, size: usize, kind: u32) -> i32;
}

#[cfg(windows)]
fn allocate(length: usize) -> Option<NonNull<u8>> {
    const RESERVE_COMMIT: u32 = 0x3000;
    const PAGE_READWRITE: u32 = 4;
    // SAFETY: a null address asks Windows to choose a fresh, page-aligned extent.
    NonNull::new(
        unsafe { VirtualAlloc(std::ptr::null_mut(), length, RESERVE_COMMIT, PAGE_READWRITE) }
            .cast(),
    )
}

#[cfg(unix)]
fn allocate(length: usize) -> Option<NonNull<u8>> {
    // SAFETY: no file descriptor, no fixed address, fresh private pages.
    let address = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            length,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        )
    };
    if address == libc::MAP_FAILED {
        return None;
    }
    if address.is_null() {
        // SAFETY: release the unusable mapping at address zero.
        unsafe {
            libc::munmap(address, length);
        }
    }
    NonNull::new(address.cast())
}

impl Drop for Pages {
    fn drop(&mut self) {
        // SAFETY: all borrows have ended and this is the only owner.
        unsafe {
            #[cfg(windows)]
            VirtualFree(self.start.as_ptr().cast(), 0, 0x8000);
            #[cfg(unix)]
            libc::munmap(self.start.as_ptr().cast(), self.length);
        }
    }
}
