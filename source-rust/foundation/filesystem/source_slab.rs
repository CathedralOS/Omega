// Contiguous byte and path slabs (`WorkspaceSourceSlab`, `ContiguousSourceSlab`,
// `WorkspacePathSlab`), zero-copy slab views (`SlabBytes`, `SlabStr`), and
// direct single-read OS file transfers (`SlabWriteSlot::read_exact_from_file`,
// `read_file_exact_into_slab`) for workspace source acquisition.
//
// We eliminate per-file `Arc<[u8]>`, `Arc<str>`, `Vec<u8>`, `String`,
// `OsString`, and 64 KiB copy-chunk allocations:
// - `WorkspacePathSlab` stores all workspace directory names, file names, and
//   canonical path bytes in one contiguous `Vec<u8>` indexed by dense 8-byte
//   `ByteRange` handles.
// - `WorkspaceSourceSlab` allocates 64-byte-aligned uninitialized contiguous
//   byte chunks (`SlabStorage`) and hands out strictly disjoint `SlabWriteSlot`
//   ranges so parallel workers read files straight from their OS descriptors
//   into one contiguous buffer without pre-zeroing, intermediate copies, or
//   per-file heap allocations.
// - `SlabBytes` (16 bytes, identical to `Arc<[u8]>`) stores a direct `NonNull<u8>`
//   slice pointer plus packed `(len | utf8_state)` and `header_offset`, giving
//   zero-indirection `Deref` and O(1) zero-copy promotion to `SlabStr`.
//   to `SlabStr` in O(1) with zero allocation, zero copy, and zero rescan.

use std::alloc::{Layout, alloc, dealloc};
use std::borrow::Borrow;
use std::ffi::OsStr;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::io;
use std::mem::MaybeUninit;
use std::ops::Deref;
use std::path::Path;
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::capability::fs::File as CapabilityFile;

const SLAB_ALIGN: usize = 64;
const SLAB_HEADER_SIZE: usize = std::mem::size_of::<SlabHeader>();
const MAX_SLAB_SLICE_LEN: usize = (1 << 30) - 1;
const MAX_SLAB_CHUNK_BYTES: usize = (u32::MAX as usize) - SLAB_HEADER_SIZE;
const LEN_MASK: u32 = MAX_SLAB_SLICE_LEN as u32;
const UTF8_SHIFT: u32 = 30;
const INITIAL_WORKSPACE_SLAB_BYTES: usize = 64 * 1024;
const MAX_WORKSPACE_SLAB_CHUNK_BYTES: usize = 4 * 1024 * 1024;

const UTF8_UNCHECKED: u8 = 0;
const UTF8_VALID: u8 = 1;
const UTF8_INVALID: u8 = 2;

/// Dense 8-byte byte-range handle into a contiguous slab (`WorkspacePathSlab`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ByteRange {
    pub start: u32,
    pub len: u32,
}

impl ByteRange {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub const fn as_usize_range(self) -> std::ops::Range<usize> {
        let start = self.start as usize;
        start..(start + self.len as usize)
    }
}

/// One contiguous byte buffer storing OS-encoded names and paths for a
/// workspace capture, indexed by dense `ByteRange` handles.
#[derive(Debug, Default)]
pub struct WorkspacePathSlab {
    bytes: Vec<u8>,
}

impl WorkspacePathSlab {
    pub fn with_capacity(byte_capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(byte_capacity),
        }
    }

    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    /// Append an OS string slice (`OsStr::as_encoded_bytes`) and return its
    /// dense range handle.
    pub fn push_os_str(&mut self, value: &OsStr) -> ByteRange {
        self.push_bytes(value.as_encoded_bytes())
    }

    /// Append a host `Path` and return its dense range handle.
    pub fn push_path(&mut self, value: &Path) -> ByteRange {
        self.push_os_str(value.as_os_str())
    }

    /// Append a child path formed by joining an existing slab parent path with
    /// a single directory/file name, inserting the host path separator only
    /// when the parent does not already end in one.
    pub fn push_joined_child(&mut self, parent: ByteRange, child_name: &OsStr) -> ByteRange {
        let parent_start = parent.start as usize;
        let parent_len = parent.len as usize;
        let child_bytes = child_name.as_encoded_bytes();
        let needs_separator = if parent_len == 0 {
            false
        } else {
            let last_byte = self.bytes[parent_start + parent_len - 1];
            #[cfg(windows)]
            {
                last_byte != b'\\' && last_byte != b'/'
            }
            #[cfg(not(windows))]
            {
                last_byte != b'/'
            }
        };
        let extra = usize::from(needs_separator) + child_bytes.len();
        let start = u32::try_from(self.bytes.len()).expect("workspace path slab exceeds u32");
        self.bytes.reserve(parent_len + extra);
        self.bytes
            .extend_from_within(parent_start..(parent_start + parent_len));
        if needs_separator {
            self.bytes.push(std::path::MAIN_SEPARATOR as u8);
        }
        self.bytes.extend_from_slice(child_bytes);
        let total_len =
            u32::try_from(parent_len + extra).expect("workspace path slab entry exceeds u32");
        ByteRange {
            start,
            len: total_len,
        }
    }

    /// Append a child path formed by joining two existing slab ranges (`parent`
    /// and `child`), inserting the host path separator only when `parent` does
    /// not already end in one.
    pub fn push_joined_ranges(&mut self, parent: ByteRange, child: ByteRange) -> ByteRange {
        let parent_start = parent.start as usize;
        let parent_len = parent.len as usize;
        let child_start = child.start as usize;
        let child_len = child.len as usize;
        let needs_separator = if parent_len == 0 {
            false
        } else {
            let last_byte = self.bytes[parent_start + parent_len - 1];
            #[cfg(windows)]
            {
                last_byte != b'\\' && last_byte != b'/'
            }
            #[cfg(not(windows))]
            {
                last_byte != b'/'
            }
        };
        let extra = usize::from(needs_separator) + child_len;
        let start = u32::try_from(self.bytes.len()).expect("workspace path slab exceeds u32");
        self.bytes.reserve(parent_len + extra);
        self.bytes
            .extend_from_within(parent_start..(parent_start + parent_len));
        if needs_separator {
            self.bytes.push(std::path::MAIN_SEPARATOR as u8);
        }
        self.bytes
            .extend_from_within(child_start..(child_start + child_len));
        let total_len =
            u32::try_from(parent_len + extra).expect("workspace path slab entry exceeds u32");
        ByteRange {
            start,
            len: total_len,
        }
    }

    /// Append raw bytes (must be valid `OsStr` encoding if retrieved via
    /// `os_str` / `path`).
    pub fn push_bytes(&mut self, raw: &[u8]) -> ByteRange {
        let start = u32::try_from(self.bytes.len()).expect("workspace path slab exceeds u32");
        let len = u32::try_from(raw.len()).expect("workspace path slab entry exceeds u32");
        self.bytes.extend_from_slice(raw);
        ByteRange { start, len }
    }

    #[inline]
    pub fn bytes(&self, range: ByteRange) -> &[u8] {
        &self.bytes[range.as_usize_range()]
    }

    #[inline]
    pub fn os_str(&self, range: ByteRange) -> &OsStr {
        // SAFETY: Every range passed to `os_str` was written from
        // `OsStr::as_encoded_bytes` or joined with an ASCII path separator,
        // preserving valid WTF-8 on Windows and raw bytes on Unix.
        unsafe { OsStr::from_encoded_bytes_unchecked(self.bytes(range)) }
    }

    #[inline]
    pub fn path(&self, range: ByteRange) -> &Path {
        Path::new(self.os_str(range))
    }
}

/// Flat `(offset, len)` byte range inside a `ContiguousSourceSlab`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SlabRange {
    pub offset: u64,
    pub len: u32,
}

impl SlabRange {
    pub const EMPTY: Self = Self { offset: 0, len: 0 };

    #[inline]
    pub const fn as_usize_range(self) -> std::ops::Range<usize> {
        let start = self.offset as usize;
        start..(start + self.len as usize)
    }
}

/// Single-allocation refcounted header prepended to every 64-byte-aligned
/// contiguous source slab chunk (`[SlabHeader (64B) | payload bytes...]`).
///
/// Storing the header immediately before the payload bytes lets `SlabBytes` and
/// `SlabStr` be exactly 16 bytes (matching `Arc<[u8]>` / `Arc<str>`) with a
/// direct payload `NonNull<u8>` pointer (zero pointer indirection on `Deref`),
/// recovering the header address via `ptr.sub(header_offset)` only on `clone`,
/// `drop`, `shares_slab`, and `strong_count`.
#[repr(C, align(64))]
struct SlabHeader {
    strong: AtomicUsize, // 0 for static `EMPTY_SLAB`; >= 1 for heap chunks.
    alloc_size: usize, // Total allocation size (`SLAB_HEADER_SIZE + capacity`); 0 for static empty.
}

#[repr(C, align(64))]
struct StaticEmptySlab {
    header: SlabHeader,
    sentinel: [u8; SLAB_ALIGN],
}

static EMPTY_SLAB: StaticEmptySlab = StaticEmptySlab {
    header: SlabHeader {
        strong: AtomicUsize::new(0),
        alloc_size: 0,
    },
    sentinel: [0; SLAB_ALIGN],
};

const _: () = assert!(std::mem::size_of::<SlabHeader>() == SLAB_ALIGN);
const _: () = assert!(std::mem::size_of::<SlabBytes>() == 16);
const _: () = assert!(std::mem::size_of::<Option<SlabBytes>>() == 16);
const _: () = assert!(std::mem::size_of::<SlabStr>() == 16);
const _: () = assert!(std::mem::size_of::<Option<SlabStr>>() == 16);

#[inline]
const fn pack_len_utf8(len: u32, utf8_state: u8) -> u32 {
    debug_assert!(len <= LEN_MASK);
    debug_assert!(utf8_state <= 3);
    len | ((utf8_state as u32) << UTF8_SHIFT)
}

#[inline]
fn empty_header_ptr() -> NonNull<SlabHeader> {
    let base = (&raw const EMPTY_SLAB).cast::<SlabHeader>().cast_mut();
    // SAFETY: `EMPTY_SLAB` is a live static object.
    unsafe { NonNull::new_unchecked(base) }
}

#[inline]
fn empty_data_ptr() -> NonNull<u8> {
    let base = (&raw const EMPTY_SLAB).cast::<u8>().cast_mut();
    // SAFETY: `EMPTY_SLAB` has size `2 * SLAB_ALIGN`; offset `SLAB_HEADER_SIZE`
    // points directly at `EMPTY_SLAB.sentinel[0]` within the same provenance.
    unsafe { NonNull::new_unchecked(base.add(SLAB_HEADER_SIZE)) }
}

#[inline]
unsafe fn retain_slab_header(header_ptr: *const SlabHeader) {
    let header = unsafe { &*header_ptr };
    if header.alloc_size != 0 {
        let previous = header.strong.fetch_add(1, Ordering::Relaxed);
        if previous > isize::MAX as usize {
            std::process::abort();
        }
    }
}

#[inline]
unsafe fn release_slab_header(header_ptr: *mut SlabHeader) {
    let header = unsafe { &*header_ptr };
    let alloc_size = header.alloc_size;
    if alloc_size != 0 && header.strong.fetch_sub(1, Ordering::Release) == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        // SAFETY: `header_ptr` was allocated with `Layout::from_size_align(alloc_size, SLAB_ALIGN)`
        // and the strong reference count has just dropped to zero.
        unsafe {
            let layout = Layout::from_size_align_unchecked(alloc_size, SLAB_ALIGN);
            dealloc(header_ptr.cast::<u8>(), layout);
        }
    }
}

/// Owned reference to one single-allocation contiguous source slab chunk.
struct SlabChunk(NonNull<SlabHeader>);

// SAFETY: `SlabChunk` manages its allocation via `AtomicUsize` reference
// counting; published `SlabBytes` views are strictly immutable and
// `SlabWriteSlot` ranges are pairwise disjoint.
unsafe impl Send for SlabChunk {}
unsafe impl Sync for SlabChunk {}

impl Clone for SlabChunk {
    #[inline]
    fn clone(&self) -> Self {
        // SAFETY: `self.0` points to a valid live `SlabHeader`.
        unsafe { retain_slab_header(self.0.as_ptr()) };
        Self(self.0)
    }
}

impl Drop for SlabChunk {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: `self.0` points to a valid live `SlabHeader`.
        unsafe { release_slab_header(self.0.as_ptr()) };
    }
}

impl SlabChunk {
    #[inline]
    fn empty() -> Self {
        Self(empty_header_ptr())
    }

    fn new_uninit(capacity: usize) -> io::Result<Self> {
        if capacity == 0 {
            return Ok(Self::empty());
        }
        if capacity > MAX_SLAB_CHUNK_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "source slab chunk exceeds maximum capacity",
            ));
        }
        let alloc_size = SLAB_HEADER_SIZE.checked_add(capacity).ok_or_else(|| {
            io::Error::new(io::ErrorKind::OutOfMemory, "source slab layout overflow")
        })?;
        let layout = Layout::from_size_align(alloc_size, SLAB_ALIGN).map_err(|_| {
            io::Error::new(io::ErrorKind::OutOfMemory, "invalid source slab layout")
        })?;
        // SAFETY: `alloc_size >= SLAB_HEADER_SIZE > 0` and `layout` is valid.
        let raw = unsafe { alloc(layout) };
        let Some(ptr) = NonNull::new(raw) else {
            return Err(io::Error::new(
                io::ErrorKind::OutOfMemory,
                "cannot allocate contiguous source slab",
            ));
        };
        let header_ptr = ptr.cast::<SlabHeader>();
        // SAFETY: `ptr` is 64-byte aligned with at least `SLAB_HEADER_SIZE` bytes.
        unsafe {
            header_ptr.as_ptr().write(SlabHeader {
                strong: AtomicUsize::new(1),
                alloc_size,
            });
        }
        Ok(Self(header_ptr))
    }

    fn from_slice(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Self::empty();
        }
        assert!(
            bytes.len() <= MAX_SLAB_SLICE_LEN,
            "slab byte slice exceeds 1 GiB limit"
        );
        let chunk = Self::new_uninit(bytes.len()).expect("slab allocation failed");
        // SAFETY: `chunk` owns `bytes.len()` uninitialized payload bytes at `data_mut_ptr()`.
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), chunk.data_mut_ptr(), bytes.len());
        }
        chunk
    }

    #[inline]
    fn data_ptr(&self) -> *const u8 {
        // SAFETY: Payload starts immediately after the 64-byte `SlabHeader`.
        unsafe { self.0.as_ptr().cast::<u8>().add(SLAB_HEADER_SIZE) }
    }

    #[inline]
    fn data_mut_ptr(&self) -> *mut u8 {
        // SAFETY: Payload starts immediately after the 64-byte `SlabHeader`.
        unsafe { self.0.as_ptr().cast::<u8>().add(SLAB_HEADER_SIZE) }
    }

    #[inline]
    fn capacity(&self) -> usize {
        // SAFETY: `self.0` points to a live `SlabHeader`.
        let alloc_size = unsafe { (*self.0.as_ptr()).alloc_size };
        alloc_size.saturating_sub(SLAB_HEADER_SIZE)
    }

    #[inline]
    fn into_raw(self) -> NonNull<SlabHeader> {
        let ptr = self.0;
        std::mem::forget(self);
        ptr
    }
}

/// Exclusive write reservation for one file inside a contiguous `SlabChunk`.
/// Consuming it via `read_exact_from_file` initializes every byte once directly
/// from the OS descriptor and freezes an immutable 16-byte `SlabBytes` view
/// without extra atomic reference-count traffic.
pub struct SlabWriteSlot {
    chunk: SlabChunk,
    offset: u32,
    len: u32,
}

// SAFETY: Every `SlabWriteSlot` owns a pairwise-disjoint uninitialized byte
// range `[offset .. offset + len]` inside `chunk`, created exclusively by
// `&mut WorkspaceSourceSlab` / `read_file_exact_into_slab` before any shared
// `SlabBytes` view of that range is constructed.
unsafe impl Send for SlabWriteSlot {}

/// Outcome of reading a file directly into a `SlabWriteSlot`.
#[derive(Debug)]
pub enum SlabReadOutcome {
    Complete(SlabBytes),
    SizeChanged,
}

impl SlabWriteSlot {
    #[inline]
    pub fn empty() -> Self {
        Self {
            chunk: SlabChunk::empty(),
            offset: 0,
            len: 0,
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub const fn range(&self) -> SlabRange {
        SlabRange {
            offset: self.offset as u64,
            len: self.len,
        }
    }

    /// Read exact `self.len()` bytes directly from `file` into this slot
    /// without pre-zeroing or intermediate buffers, then freeze into a
    /// zero-copy `SlabBytes` view.
    pub fn read_exact_from_file(
        self,
        file: &mut CapabilityFile,
        check_utf8: bool,
    ) -> io::Result<SlabReadOutcome> {
        if self.len == 0 {
            // Probe one byte on the stack so a file that grew from 0 bytes
            // before reading is immediately detected without allocating.
            let mut probe = [0u8; 1];
            if read_into_slice_once(file, &mut probe)? > 0 {
                return Ok(SlabReadOutcome::SizeChanged);
            }
            return Ok(SlabReadOutcome::Complete(SlabBytes::empty()));
        }
        let len = self.len as usize;
        // SAFETY: `self` exclusively owns `[offset .. offset + len]` in
        // `self.chunk` and no shared `SlabBytes` aliases this range.
        let destination = unsafe {
            std::slice::from_raw_parts_mut(
                self.chunk
                    .data_mut_ptr()
                    .add(self.offset as usize)
                    .cast::<MaybeUninit<u8>>(),
                len,
            )
        };
        let mut filled = 0usize;
        while filled < len {
            let count = read_into_uninit_once(file, &mut destination[filled..])?;
            if count == 0 {
                return Ok(SlabReadOutcome::SizeChanged);
            }
            filled += count;
        }
        // SAFETY: `filled == len` proves all bytes in `[offset .. offset + len]`
        // are initialized, and consuming `self` transfers ownership permanently.
        let mut bytes =
            SlabBytes::from_owned_chunk(self.chunk, self.offset as usize, len, UTF8_UNCHECKED);
        if check_utf8 {
            bytes = bytes.with_utf8_checked();
        }
        Ok(SlabReadOutcome::Complete(bytes))
    }

    /// Copy an existing byte slice into this reserved slot and freeze into a
    /// `SlabBytes` view.
    pub fn write_slice(self, source: &[u8], check_utf8: bool) -> SlabBytes {
        assert_eq!(source.len(), self.len as usize);
        if self.len == 0 {
            return SlabBytes::empty();
        }
        // SAFETY: `self` exclusively owns `[offset .. offset + len]` in
        // `self.chunk`, and `source` has exact length `self.len`.
        unsafe {
            std::ptr::copy_nonoverlapping(
                source.as_ptr(),
                self.chunk.data_mut_ptr().add(self.offset as usize),
                source.len(),
            );
        }
        let mut bytes = SlabBytes::from_owned_chunk(
            self.chunk,
            self.offset as usize,
            source.len(),
            UTF8_UNCHECKED,
        );
        if check_utf8 {
            bytes = bytes.with_utf8_checked();
        }
        bytes
    }
}

/// Monotonic append-only contiguous slab allocator owned by one workspace
/// acquisition scope. Packs all workspace files into a small sequence of
/// single-allocation 64-byte-aligned contiguous slabs without per-file heap
/// allocations or pre-zeroing.
pub struct WorkspaceSourceSlab {
    current: Option<(SlabChunk, usize)>,
    next_chunk_bytes: usize,
    chunk_count: usize,
    total_bytes_reserved: u64,
}

impl Default for WorkspaceSourceSlab {
    fn default() -> Self {
        Self::new()
    }
}

impl WorkspaceSourceSlab {
    pub const fn new() -> Self {
        Self {
            current: None,
            next_chunk_bytes: INITIAL_WORKSPACE_SLAB_BYTES,
            chunk_count: 0,
            total_bytes_reserved: 0,
        }
    }

    #[inline]
    pub const fn chunk_count(&self) -> usize {
        self.chunk_count
    }

    #[inline]
    pub const fn total_bytes_reserved(&self) -> u64 {
        self.total_bytes_reserved
    }

    fn ensure_chunk(&mut self, needed: usize) -> io::Result<(&SlabChunk, usize)> {
        let needs_new = match &self.current {
            Some((chunk, cursor)) => chunk.capacity().saturating_sub(*cursor) < needed,
            None => true,
        };
        if needs_new {
            let chunk_bytes = needed.max(self.next_chunk_bytes).min(MAX_SLAB_CHUNK_BYTES);
            if chunk_bytes < needed {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "source slab request exceeds maximum chunk capacity",
                ));
            }
            let chunk = SlabChunk::new_uninit(chunk_bytes)?;
            self.next_chunk_bytes = self
                .next_chunk_bytes
                .saturating_mul(2)
                .min(MAX_WORKSPACE_SLAB_CHUNK_BYTES);
            self.chunk_count += 1;
            self.current = Some((chunk, 0));
        }
        let (chunk, cursor) = self.current.as_ref().expect("chunk just installed");
        Ok((chunk, *cursor))
    }

    /// Reserve one contiguous `SlabWriteSlot` for `len` bytes.
    pub fn reserve_one(&mut self, len: usize) -> io::Result<SlabWriteSlot> {
        if len > MAX_SLAB_SLICE_LEN {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "source file exceeds 1 GiB slab slice limit",
            ));
        }
        if len == 0 {
            return Ok(SlabWriteSlot::empty());
        }
        let (chunk, cursor) = self.ensure_chunk(len)?;
        let chunk = chunk.clone();
        let offset = u32::try_from(cursor).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "source slab offset overflow")
        })?;
        self.current.as_mut().expect("chunk present").1 = cursor + len;
        self.total_bytes_reserved = self.total_bytes_reserved.saturating_add(len as u64);
        Ok(SlabWriteSlot {
            chunk,
            offset,
            len: len as u32,
        })
    }

    /// Reserve disjoint contiguous `SlabWriteSlot`s for an entire batch of file
    /// lengths in one contiguous chunk.
    pub fn reserve_batch(&mut self, lengths: &[usize]) -> io::Result<Vec<SlabWriteSlot>> {
        let mut total = 0usize;
        for &len in lengths {
            if len > MAX_SLAB_SLICE_LEN {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "source file exceeds 1 GiB slab slice limit",
                ));
            }
            total = total.checked_add(len).ok_or_else(|| {
                io::Error::new(io::ErrorKind::OutOfMemory, "source slab batch overflow")
            })?;
        }
        let mut slots = Vec::with_capacity(lengths.len());
        if total == 0 {
            for _ in lengths {
                slots.push(SlabWriteSlot::empty());
            }
            return Ok(slots);
        }
        let (chunk, start_cursor) = self.ensure_chunk(total)?;
        let chunk = chunk.clone();
        let mut cursor = start_cursor;
        for &len in lengths {
            if len == 0 {
                slots.push(SlabWriteSlot::empty());
            } else {
                let offset = u32::try_from(cursor).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "source slab offset overflow")
                })?;
                slots.push(SlabWriteSlot {
                    chunk: chunk.clone(),
                    offset,
                    len: len as u32,
                });
                cursor += len;
            }
        }
        self.current.as_mut().expect("chunk present").1 = cursor;
        self.total_bytes_reserved = self.total_bytes_reserved.saturating_add(total as u64);
        Ok(slots)
    }

    /// Read one file directly into the workspace slab without a per-file heap
    /// allocation.
    pub fn read_file_exact(
        &mut self,
        file: &mut CapabilityFile,
        expected_len: usize,
        check_utf8: bool,
    ) -> io::Result<SlabReadOutcome> {
        let slot = self.reserve_one(expected_len)?;
        slot.read_exact_from_file(file, check_utf8)
    }
}

/// Builder that pre-sizes one contiguous byte buffer for a batch of files so
/// parallel workers can read directly into disjoint mutable slices.
pub struct ContiguousSourceSlabBuilder {
    chunk: SlabChunk,
    len: usize,
    ranges: Vec<SlabRange>,
}

impl ContiguousSourceSlabBuilder {
    pub fn try_with_capacity(total_bytes: usize, file_count: usize) -> io::Result<Self> {
        let chunk = SlabChunk::new_uninit(total_bytes)?;
        let mut ranges = Vec::new();
        ranges.try_reserve_exact(file_count).map_err(|_| {
            io::Error::new(
                io::ErrorKind::OutOfMemory,
                "cannot reserve source slab range table",
            )
        })?;
        Ok(Self {
            chunk,
            len: 0,
            ranges,
        })
    }

    /// Reserve `len` bytes in the contiguous buffer and record its flat range.
    pub fn reserve_entry(&mut self, len: usize) -> io::Result<SlabRange> {
        if len > MAX_SLAB_SLICE_LEN {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "source file exceeds 1 GiB slab slice limit",
            ));
        }
        let next_len = self.len.checked_add(len).ok_or_else(|| {
            io::Error::new(io::ErrorKind::OutOfMemory, "source slab offset overflow")
        })?;
        if next_len > self.chunk.capacity() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "source slab reservation exceeds pre-sized capacity",
            ));
        }
        if len > 0 {
            // SAFETY: `self` uniquely owns `[self.len .. next_len]` before freeze;
            // zero-init so `as_mut_bytes()` exposes initialized `&mut [u8]`.
            unsafe {
                std::ptr::write_bytes(self.chunk.data_mut_ptr().add(self.len), 0, len);
            }
        }
        let range = SlabRange {
            offset: self.len as u64,
            len: len as u32,
        };
        self.len = next_len;
        self.ranges.push(range);
        Ok(range)
    }

    #[inline]
    pub fn as_mut_bytes(&mut self) -> &mut [u8] {
        // SAFETY: `0..self.len` has been initialized by `reserve_entry` and `self`
        // holds the unique reference to `self.chunk`.
        unsafe { std::slice::from_raw_parts_mut(self.chunk.data_mut_ptr(), self.len) }
    }

    #[inline]
    pub fn ranges(&self) -> &[SlabRange] {
        &self.ranges
    }

    /// Freeze the contiguous buffer into a shared `ContiguousSourceSlab` in
    /// O(1) without copying.
    pub fn freeze(self) -> ContiguousSourceSlab {
        ContiguousSourceSlab {
            chunk: self.chunk,
            total_bytes: self.len,
            ranges: self.ranges.into_boxed_slice(),
        }
    }
}

/// Frozen contiguous workspace source byte slab addressed by dense `SlabRange`s.
#[derive(Clone)]
pub struct ContiguousSourceSlab {
    chunk: SlabChunk,
    total_bytes: usize,
    ranges: Box<[SlabRange]>,
}

impl fmt::Debug for ContiguousSourceSlab {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ContiguousSourceSlab")
            .field("entries", &self.ranges.len())
            .field("total_bytes", &self.total_bytes)
            .finish()
    }
}

impl ContiguousSourceSlab {
    #[inline]
    pub fn len(&self) -> usize {
        self.ranges.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    #[inline]
    pub fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    #[inline]
    pub fn slice(&self, index: usize) -> SlabBytes {
        let range = self.ranges[index];
        SlabBytes::from_owned_chunk(
            self.chunk.clone(),
            range.offset as usize,
            range.len as usize,
            UTF8_UNCHECKED,
        )
    }

    #[inline]
    pub fn bytes_at(&self, index: usize) -> &[u8] {
        let range = self.ranges[index];
        let offset = range.offset as usize;
        let len = range.len as usize;
        assert!(offset.saturating_add(len) <= self.total_bytes);
        // SAFETY: `ContiguousSourceSlab` only wraps fully initialized bytes
        // covering `0..self.total_bytes`.
        unsafe { std::slice::from_raw_parts(self.chunk.data_ptr().add(offset), len) }
    }
}

/// Zero-copy 16-byte shared byte slice backed by a contiguous workspace source
/// slab (`size_of::<SlabBytes>() == 16`, identical to `Arc<[u8]>`).
///
/// Stores a direct payload `NonNull<u8>` pointer so `Deref<Target = [u8]>` and
/// `SlabStr::as_str()` execute with zero pointer chasing and zero branches,
/// plus a 2-bit inline UTF-8 state tag so validated `.omg` files promote to
/// `SlabStr` in O(1) without allocating, copying, or rescanning.
#[repr(C)]
pub struct SlabBytes {
    ptr: NonNull<u8>,
    len_and_utf8: u32,
    header_offset: u32,
}

// SAFETY: `SlabBytes` references immutable initialized bytes in a refcounted
// `SlabHeader` allocation (or static immortal `EMPTY_SLAB`).
unsafe impl Send for SlabBytes {}
unsafe impl Sync for SlabBytes {}

impl Clone for SlabBytes {
    #[inline]
    fn clone(&self) -> Self {
        // SAFETY: `self.header_ptr()` points to a live `SlabHeader`.
        unsafe { retain_slab_header(self.header_ptr()) };
        Self {
            ptr: self.ptr,
            len_and_utf8: self.len_and_utf8,
            header_offset: self.header_offset,
        }
    }
}

impl Drop for SlabBytes {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: `self.header_ptr()` points to a live `SlabHeader`.
        unsafe { release_slab_header(self.header_ptr()) };
    }
}

impl SlabBytes {
    #[inline]
    pub fn empty() -> Self {
        Self {
            ptr: empty_data_ptr(),
            len_and_utf8: pack_len_utf8(0, UTF8_VALID),
            header_offset: SLAB_HEADER_SIZE as u32,
        }
    }

    #[inline]
    fn header_ptr(&self) -> *mut SlabHeader {
        // SAFETY: `self.ptr` was derived from `header_ptr.byte_add(header_offset)`.
        unsafe {
            self.ptr
                .as_ptr()
                .sub(self.header_offset as usize)
                .cast::<SlabHeader>()
        }
    }

    #[inline]
    const fn len_raw(&self) -> usize {
        (self.len_and_utf8 & LEN_MASK) as usize
    }

    #[inline]
    const fn utf8_state_raw(&self) -> u8 {
        (self.len_and_utf8 >> UTF8_SHIFT) as u8
    }

    #[inline]
    fn set_utf8_state(&mut self, state: u8) {
        self.len_and_utf8 = pack_len_utf8(self.len_and_utf8 & LEN_MASK, state);
    }

    fn from_owned_chunk(chunk: SlabChunk, offset: usize, len: usize, utf8_state: u8) -> Self {
        if len == 0 {
            return Self::empty();
        }
        assert!(len <= MAX_SLAB_SLICE_LEN, "slab slice exceeds 1 GiB limit");
        assert!(offset.saturating_add(len) <= chunk.capacity());
        let header_offset =
            u32::try_from(SLAB_HEADER_SIZE + offset).expect("slab header offset exceeds u32");
        let header_ptr = chunk.into_raw();
        // SAFETY: `header_offset` lies within the allocation starting at `header_ptr`.
        let ptr = unsafe {
            NonNull::new_unchecked(header_ptr.as_ptr().cast::<u8>().add(header_offset as usize))
        };
        Self {
            ptr,
            len_and_utf8: pack_len_utf8(len as u32, utf8_state),
            header_offset,
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.ptr == other.ptr && self.len_raw() == other.len_raw()
    }

    /// True when both non-empty views point into the same contiguous slab allocation.
    #[inline]
    pub fn shares_slab(&self, other: &Self) -> bool {
        self.header_ptr() == other.header_ptr()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        // SAFETY: `self.header_ptr()` points to a live `SlabHeader`.
        let header = unsafe { &*self.header_ptr() };
        if header.alloc_size == 0 {
            1
        } else {
            header.strong.load(Ordering::Acquire)
        }
    }

    #[inline]
    pub fn utf8_valid_cached(&self) -> Option<bool> {
        match self.utf8_state_raw() {
            UTF8_VALID => Some(true),
            UTF8_INVALID => Some(false),
            _ => None,
        }
    }

    /// Validate UTF-8 once and record the outcome inline so downstream
    /// `try_into_str` / `as_str` calls finish in O(1) without rescanning.
    #[inline]
    pub fn with_utf8_checked(mut self) -> Self {
        if self.utf8_state_raw() == UTF8_UNCHECKED {
            let state = if std::str::from_utf8(self.as_ref()).is_ok() {
                UTF8_VALID
            } else {
                UTF8_INVALID
            };
            self.set_utf8_state(state);
        }
        self
    }

    #[inline]
    pub fn as_str(&self) -> Result<&str, std::str::Utf8Error> {
        if self.utf8_state_raw() == UTF8_VALID {
            // SAFETY: `UTF8_VALID` is only set after `std::str::from_utf8`
            // succeeded on this immutable slice (or from a valid `str`).
            return Ok(unsafe { std::str::from_utf8_unchecked(self.as_ref()) });
        }
        std::str::from_utf8(self.as_ref())
    }

    /// Promote to a zero-copy `SlabStr` in O(1) when UTF-8 was already verified
    /// (zero allocation, zero copy, zero rescan).
    #[inline]
    pub fn try_into_str(mut self) -> Result<SlabStr, std::str::Utf8Error> {
        if self.utf8_state_raw() != UTF8_VALID {
            std::str::from_utf8(self.as_ref())?;
            self.set_utf8_state(UTF8_VALID);
        }
        Ok(SlabStr(self))
    }
}

impl Default for SlabBytes {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Deref for SlabBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        // SAFETY: `self.ptr` points directly to `self.len_raw()` initialized
        // immutable bytes inside a live slab allocation (or `EMPTY_SLAB`).
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len_raw()) }
    }
}

impl AsRef<[u8]> for SlabBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl Borrow<[u8]> for SlabBytes {
    #[inline]
    fn borrow(&self) -> &[u8] {
        self
    }
}

impl fmt::Debug for SlabBytes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_ref(), formatter)
    }
}

impl PartialEq for SlabBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || self.as_ref() == other.as_ref()
    }
}

impl Eq for SlabBytes {}

impl PartialEq<[u8]> for SlabBytes {
    #[inline]
    fn eq(&self, other: &[u8]) -> bool {
        self.as_ref() == other
    }
}

impl PartialEq<&[u8]> for SlabBytes {
    #[inline]
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_ref() == *other
    }
}

impl Hash for SlabBytes {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_ref().hash(state);
    }
}

impl From<&[u8]> for SlabBytes {
    fn from(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Self::empty();
        }
        let chunk = SlabChunk::from_slice(bytes);
        Self::from_owned_chunk(chunk, 0, bytes.len(), UTF8_UNCHECKED)
    }
}

impl From<Vec<u8>> for SlabBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self::from(bytes.as_slice())
    }
}

impl<const LENGTH: usize> From<&[u8; LENGTH]> for SlabBytes {
    fn from(bytes: &[u8; LENGTH]) -> Self {
        Self::from(bytes.as_slice())
    }
}

impl From<Box<[u8]>> for SlabBytes {
    fn from(bytes: Box<[u8]>) -> Self {
        Self::from(bytes.as_ref())
    }
}

impl From<&str> for SlabBytes {
    fn from(text: &str) -> Self {
        if text.is_empty() {
            return Self::empty();
        }
        let chunk = SlabChunk::from_slice(text.as_bytes());
        Self::from_owned_chunk(chunk, 0, text.len(), UTF8_VALID)
    }
}

impl From<String> for SlabBytes {
    fn from(text: String) -> Self {
        Self::from(text.as_str())
    }
}

impl From<SlabStr> for SlabBytes {
    #[inline]
    fn from(text: SlabStr) -> Self {
        text.0
    }
}

impl record_storage::Record for SlabBytes {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let (identity, first) = output.shared_identity(self.as_ref() as *const [u8], self.len())?;
        identity.write(output)?;
        first.write(output)?;
        if first {
            output.record(|output| {
                output.sequence(self.len())?;
                output.extend(self.as_ref())
            })?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let identity = u64::read(input)?;
        if !bool::read(input)? {
            return input.shared::<Self>(identity);
        }
        input.begin_shared(identity)?;
        let value = input.record(|input| {
            let length = input.sequence::<u8>()?;
            if length > MAX_SLAB_SLICE_LEN {
                return Err(input.error("slab bytes exceed 1 GiB length limit"));
            }
            let slice = input.take(length)?;
            Ok(Self::from(slice))
        })?;
        input.finish_shared(identity, value)
    }
}

/// Zero-copy 16-byte UTF-8 validated string view over a contiguous `SlabBytes`
/// slice (`size_of::<SlabStr>() == 16`, identical to `Arc<str>`).
#[derive(Clone)]
#[repr(transparent)]
pub struct SlabStr(SlabBytes);

impl SlabStr {
    #[inline]
    pub fn empty() -> Self {
        Self(SlabBytes::empty())
    }

    #[inline]
    pub fn from_utf8(bytes: SlabBytes) -> Result<Self, std::str::Utf8Error> {
        bytes.try_into_str()
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        debug_assert_eq!(self.0.utf8_state_raw(), UTF8_VALID);
        // SAFETY: `SlabStr` is only constructed with `UTF8_VALID`, and
        // `self.0.ptr` points directly to `len_raw()` valid UTF-8 bytes.
        unsafe {
            std::str::from_utf8_unchecked(std::slice::from_raw_parts(
                self.0.ptr.as_ptr(),
                self.0.len_raw(),
            ))
        }
    }

    #[inline]
    pub const fn as_slab_bytes(&self) -> &SlabBytes {
        &self.0
    }

    #[inline]
    pub fn into_slab_bytes(self) -> SlabBytes {
        self.0
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.0.ptr_eq(&other.0)
    }

    /// True when both views point into the same contiguous slab allocation.
    #[inline]
    pub fn shares_slab(&self, other: &Self) -> bool {
        self.0.shares_slab(&other.0)
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        self.0.strong_count()
    }

    /// Zero-copy subslice asserting UTF-8 char boundaries.
    pub fn slice(&self, range: std::ops::Range<usize>) -> Self {
        assert!(self.as_str().is_char_boundary(range.start));
        assert!(self.as_str().is_char_boundary(range.end));
        assert!(range.start <= range.end);
        let len = range.end - range.start;
        if len == 0 {
            return Self::empty();
        }
        // SAFETY: `self.0.header_ptr()` is live and `range.start <= self.len()`.
        unsafe { retain_slab_header(self.0.header_ptr()) };
        let ptr = unsafe { NonNull::new_unchecked(self.0.ptr.as_ptr().add(range.start)) };
        let header_offset = self
            .0
            .header_offset
            .checked_add(range.start as u32)
            .expect("slab subslice header offset overflow");
        Self(SlabBytes {
            ptr,
            len_and_utf8: pack_len_utf8(len as u32, UTF8_VALID),
            header_offset,
        })
    }
}

impl Default for SlabStr {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Deref for SlabStr {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for SlabStr {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl Borrow<str> for SlabStr {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Debug for SlabStr {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), formatter)
    }
}

impl fmt::Display for SlabStr {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), formatter)
    }
}

impl PartialEq for SlabStr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || self.as_str() == other.as_str()
    }
}

impl Eq for SlabStr {}

impl PartialEq<str> for SlabStr {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for SlabStr {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<String> for SlabStr {
    #[inline]
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other.as_str()
    }
}

impl PartialEq<SlabStr> for &str {
    #[inline]
    fn eq(&self, other: &SlabStr) -> bool {
        *self == other.as_str()
    }
}

impl PartialOrd for SlabStr {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SlabStr {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl Hash for SlabStr {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl From<String> for SlabStr {
    #[inline]
    fn from(text: String) -> Self {
        Self(SlabBytes::from(text))
    }
}

impl From<&str> for SlabStr {
    #[inline]
    fn from(text: &str) -> Self {
        Self(SlabBytes::from(text))
    }
}

impl From<Box<str>> for SlabStr {
    #[inline]
    fn from(text: Box<str>) -> Self {
        Self::from(text.as_ref())
    }
}

impl record_storage::Record for SlabStr {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let (identity, first) = output.shared_identity(self.as_str() as *const str, self.len())?;
        identity.write(output)?;
        first.write(output)?;
        if first {
            output.sequence(self.len())?;
            output.extend(self.as_bytes())?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let identity = u64::read(input)?;
        if !bool::read(input)? {
            return input.shared::<Self>(identity);
        }
        input.begin_shared(identity)?;
        let length = input.sequence::<u8>()?;
        if length > MAX_SLAB_SLICE_LEN {
            return Err(input.error("slab text exceeds 1 GiB length limit"));
        }
        let text =
            std::str::from_utf8(input.take(length)?).map_err(|_| input.error("invalid UTF-8"))?;
        input.finish_shared(identity, Self::from(text))
    }
}

/// Outcome of reading an exact expected byte count from an opened file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadExactOutcome {
    Complete,
    UnexpectedEof,
}

/// Read directly into an initialized mutable slice in the minimum number of OS
/// `read()` calls (typically 1 syscall regardless of file size).
pub fn read_file_exact_into_slice(
    file: &mut CapabilityFile,
    destination: &mut [u8],
) -> io::Result<ReadExactOutcome> {
    let mut filled = 0usize;
    while filled < destination.len() {
        let count = read_into_slice_once(file, &mut destination[filled..])?;
        if count == 0 {
            return Ok(ReadExactOutcome::UnexpectedEof);
        }
        filled += count;
    }
    Ok(ReadExactOutcome::Complete)
}

/// Read one standalone file directly into an exact-sized uninitialized
/// `SlabStorage` allocation (1 OS `read()` / `ReadFile`, zero pre-zeroing,
/// zero intermediate buffers). Used only outside an active `WorkspaceSourceSlab`.
pub fn read_file_exact_into_slab(
    file: &mut CapabilityFile,
    expected_len: usize,
    check_utf8: bool,
) -> io::Result<SlabReadOutcome> {
    if expected_len > MAX_SLAB_SLICE_LEN {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "source file exceeds 1 GiB slab slice limit",
        ));
    }
    let chunk = SlabChunk::new_uninit(expected_len)?;
    let slot = SlabWriteSlot {
        chunk,
        offset: 0,
        len: expected_len as u32,
    };
    slot.read_exact_from_file(file, check_utf8)
}

fn read_into_slice_once(file: &mut CapabilityFile, destination: &mut [u8]) -> io::Result<usize> {
    use std::io::Read;
    loop {
        match file.read(destination) {
            Ok(count) => return Ok(count),
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
}

#[cfg(unix)]
fn read_into_uninit_once(
    file: &mut CapabilityFile,
    destination: &mut [MaybeUninit<u8>],
) -> io::Result<usize> {
    use std::os::fd::AsRawFd;
    // Cap per-call transfer at `0x7ffff000` (Linux's maximum single `read`
    // return count) so huge reads never rely on platform-specific clamping.
    const MAX_READ_BYTES: usize = 0x7fff_f000;
    let request_len = destination.len().min(MAX_READ_BYTES);
    loop {
        // SAFETY: `file` is a live open descriptor, and `destination` points
        // to `request_len` writable bytes owned exclusively by `&mut`.
        let result = unsafe {
            libc::read(
                file.as_raw_fd(),
                destination.as_mut_ptr().cast::<libc::c_void>(),
                request_len,
            )
        };
        if result >= 0 {
            return Ok(result as usize);
        }
        let error = io::Error::last_os_error();
        if error.kind() == io::ErrorKind::Interrupted {
            continue;
        }
        return Err(error);
    }
}

#[cfg(windows)]
fn read_into_uninit_once(
    file: &mut CapabilityFile,
    destination: &mut [MaybeUninit<u8>],
) -> io::Result<usize> {
    use std::ffi::c_void;
    use std::os::windows::io::{AsRawHandle, RawHandle};

    unsafe extern "system" {
        fn ReadFile(
            file: RawHandle,
            buffer: *mut c_void,
            bytes_to_read: u32,
            bytes_read: *mut u32,
            overlapped: *mut c_void,
        ) -> i32;
    }

    // ReadFile accepts a 32-bit byte count; cap cleanly below `u32::MAX`.
    const MAX_READ_BYTES: usize = 0x7fff_f000;
    let request_len = destination.len().min(MAX_READ_BYTES) as u32;
    let mut bytes_read: u32 = 0;
    // SAFETY: `file` owns a live Win32 handle, `destination` provides
    // `request_len` writable bytes, and `bytes_read` is live writable storage.
    let ok = unsafe {
        ReadFile(
            file.as_raw_handle(),
            destination.as_mut_ptr().cast::<c_void>(),
            request_len,
            &mut bytes_read,
            std::ptr::null_mut(),
        )
    };
    if ok == 0 {
        let error = io::Error::last_os_error();
        // ERROR_BROKEN_PIPE (109) signals EOF on anonymous pipes.
        if error.raw_os_error() == Some(109) {
            return Ok(0);
        }
        return Err(error);
    }
    Ok(bytes_read as usize)
}

#[cfg(not(any(unix, windows)))]
fn read_into_uninit_once(
    file: &mut CapabilityFile,
    destination: &mut [MaybeUninit<u8>],
) -> io::Result<usize> {
    for slot in destination.iter_mut() {
        slot.write(0);
    }
    // SAFETY: Every byte in `destination` was initialized to 0 above.
    let initialized = unsafe {
        std::slice::from_raw_parts_mut(destination.as_mut_ptr().cast::<u8>(), destination.len())
    };
    read_into_slice_once(file, initialized)
}

/// Reusable scoped worker pool that spawns helper threads once per workspace
/// invocation and runs borrowed closures across workers without repeated OS
/// thread creation (`clone3` / `mmap` / `munmap`).
pub struct ScopedWorkerPool {
    max_helpers: usize,
    shared: Option<Arc<PoolShared>>,
    handles: Vec<std::thread::JoinHandle<()>>,
}

struct ActiveDispatch {
    context: *const (),
    invoke: unsafe fn(*const (), usize),
    total_items: usize,
    total_workers: usize,
}

// SAFETY: `ActiveDispatch` is only installed while the caller of `run_scoped`
// blocks until `remaining_helpers == 0`, and `context` points to a `Sync` closure.
unsafe impl Send for ActiveDispatch {}

struct PoolState {
    generation: u64,
    shutdown: bool,
    dispatch: Option<ActiveDispatch>,
    remaining_helpers: usize,
    worker_panicked: bool,
}

struct PoolShared {
    state: std::sync::Mutex<PoolState>,
    wake_workers: std::sync::Condvar,
    wake_coordinator: std::sync::Condvar,
}

impl ScopedWorkerPool {
    /// Create a lazy worker pool capped at `max_total_workers` (including the
    /// calling thread). Helper threads are not spawned until the first parallel
    /// dispatch.
    pub fn new(max_total_workers: usize) -> Self {
        let available = std::thread::available_parallelism()
            .map(|count| count.get())
            .unwrap_or(1);
        let max_helpers = available.min(max_total_workers.max(1)).saturating_sub(1);
        Self {
            max_helpers,
            shared: None,
            handles: Vec::new(),
        }
    }

    fn ensure_started(&mut self) -> Option<&Arc<PoolShared>> {
        if self.max_helpers == 0 {
            return None;
        }
        if self.shared.is_none() {
            let shared = Arc::new(PoolShared {
                state: std::sync::Mutex::new(PoolState {
                    generation: 0,
                    shutdown: false,
                    dispatch: None,
                    remaining_helpers: 0,
                    worker_panicked: false,
                }),
                wake_workers: std::sync::Condvar::new(),
                wake_coordinator: std::sync::Condvar::new(),
            });
            let mut handles = Vec::with_capacity(self.max_helpers);
            for helper_index in 0..self.max_helpers {
                let worker_id = helper_index + 1;
                let shared_clone = Arc::clone(&shared);
                match std::thread::Builder::new()
                    .name(format!("omega-io-{worker_id}"))
                    .spawn(move || worker_loop(worker_id, shared_clone))
                {
                    Ok(handle) => handles.push(handle),
                    Err(_) => break,
                }
            }
            if handles.is_empty() {
                self.max_helpers = 0;
                return None;
            }
            self.max_helpers = handles.len();
            self.handles = handles;
            self.shared = Some(shared);
        }
        self.shared.as_ref()
    }

    /// Execute `body(item_index)` for every `item_index in 0..total_items`,
    /// running on the calling thread plus up to `max_helpers` persistent
    /// worker threads. Blocks until every worker finishes before returning.
    pub fn run_scoped<Body>(&mut self, total_items: usize, body: &Body)
    where
        Body: Fn(usize) + Sync,
    {
        if total_items == 0 {
            return;
        }
        if total_items == 1 || self.max_helpers == 0 {
            for item_index in 0..total_items {
                body(item_index);
            }
            return;
        }
        let Some(shared) = self.ensure_started().cloned() else {
            for item_index in 0..total_items {
                body(item_index);
            }
            return;
        };

        unsafe fn trampoline<Body: Fn(usize) + Sync>(context: *const (), item_index: usize) {
            // SAFETY: `context` points to the live `body: &Body` on the
            // coordinator's stack, and the coordinator waits until every worker
            // completes before unwinding or returning.
            let body = unsafe { &*context.cast::<Body>() };
            body(item_index);
        }

        let active_helpers = self.handles.len();
        let total_workers = active_helpers + 1;
        {
            let mut guard = shared
                .state
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            guard.generation = guard.generation.wrapping_add(1);
            guard.remaining_helpers = active_helpers;
            guard.worker_panicked = false;
            guard.dispatch = Some(ActiveDispatch {
                context: std::ptr::from_ref(body).cast::<()>(),
                invoke: trampoline::<Body>,
                total_items,
                total_workers,
            });
            shared.wake_workers.notify_all();
        }

        // Wait guard guarantees every helper finishes reading `body` even if
        // worker 0 on the calling thread panics while unwinding.
        struct WaitGuard<'pool> {
            shared: &'pool PoolShared,
            completed: bool,
        }
        impl WaitGuard<'_> {
            fn wait(&mut self) -> bool {
                if self.completed {
                    return false;
                }
                let mut guard = self
                    .shared
                    .state
                    .lock()
                    .unwrap_or_else(|poison| poison.into_inner());
                while guard.remaining_helpers > 0 {
                    guard = self
                        .shared
                        .wake_coordinator
                        .wait(guard)
                        .unwrap_or_else(|poison| poison.into_inner());
                }
                guard.dispatch = None;
                let panicked = guard.worker_panicked;
                self.completed = true;
                panicked
            }
        }
        impl Drop for WaitGuard<'_> {
            fn drop(&mut self) {
                let _ = self.wait();
            }
        }

        let mut wait_guard = WaitGuard {
            shared: &shared,
            completed: false,
        };
        let mut item_index = 0usize;
        while item_index < total_items {
            body(item_index);
            item_index += total_workers;
        }
        let worker_panicked = wait_guard.wait();
        assert!(!worker_panicked, "workspace I/O worker panicked");
    }

    /// Execute `body(item_index, &mut items[item_index])` in parallel across
    /// pairwise-disjoint mutable elements of `items`.
    pub fn run_scoped_mut<Item, Body>(&mut self, items: &mut [Item], body: &Body)
    where
        Item: Send,
        Body: Fn(usize, &mut Item) + Sync,
    {
        let total_items = items.len();
        if total_items == 0 {
            return;
        }
        if total_items == 1 || self.max_helpers == 0 {
            for (item_index, item) in items.iter_mut().enumerate() {
                body(item_index, item);
            }
            return;
        }
        struct SyncPtr<T>(*mut T);
        // SAFETY: `run_scoped` assigns each worker `worker_id + k * total_workers`,
        // so distinct workers always dereference strictly disjoint `Item` slots,
        // and `Item: Send` permits exclusive mutable access on worker threads.
        unsafe impl<T: Send> Sync for SyncPtr<T> {}
        let base = SyncPtr(items.as_mut_ptr());
        self.run_scoped(total_items, &|item_index| {
            let _ = &base;
            // SAFETY: `item_index < total_items`, and every `item_index` is
            // visited by at most one worker for the duration of `run_scoped`.
            let item = unsafe { &mut *base.0.add(item_index) };
            body(item_index, item);
        });
    }
}

impl Drop for ScopedWorkerPool {
    fn drop(&mut self) {
        if let Some(shared) = self.shared.take() {
            {
                let mut guard = shared
                    .state
                    .lock()
                    .unwrap_or_else(|poison| poison.into_inner());
                guard.shutdown = true;
                guard.generation = guard.generation.wrapping_add(1);
                shared.wake_workers.notify_all();
            }
            for handle in self.handles.drain(..) {
                let _ = handle.join();
            }
        }
    }
}

fn worker_loop(worker_id: usize, shared: Arc<PoolShared>) {
    let mut seen_generation = 0u64;
    loop {
        let (context, invoke, total_items, total_workers) = {
            let mut guard = shared
                .state
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            while !guard.shutdown
                && (guard.generation == seen_generation || guard.dispatch.is_none())
            {
                guard = shared
                    .wake_workers
                    .wait(guard)
                    .unwrap_or_else(|poison| poison.into_inner());
            }
            if guard.shutdown {
                return;
            }
            seen_generation = guard.generation;
            let dispatch = guard
                .dispatch
                .as_ref()
                .expect("dispatch present while active");
            (
                dispatch.context,
                dispatch.invoke,
                dispatch.total_items,
                dispatch.total_workers,
            )
        };

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut item_index = worker_id;
            while item_index < total_items {
                // SAFETY: `context` and `invoke` remain valid until this worker
                // decrements `remaining_helpers` below.
                unsafe { invoke(context, item_index) };
                item_index += total_workers;
            }
        }));

        let mut guard = shared
            .state
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        if result.is_err() {
            guard.worker_panicked = true;
        }
        guard.remaining_helpers -= 1;
        if guard.remaining_helpers == 0 {
            shared.wake_coordinator.notify_one();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::capability::ambient_authority;
    use crate::capability::fs::{Dir, FollowSymlinks, OpenOptions};
    use crate::temporary_directory::TemporaryDirectory;

    #[test]
    fn workspace_path_slab_packs_and_joins_paths() {
        let mut slab = WorkspacePathSlab::with_capacity(64);
        let root = slab.push_path(Path::new("/workspace"));
        let sub = slab.push_joined_child(root, OsStr::new("subsystems"));
        let leaf = slab.push_joined_child(sub, OsStr::new("main.omg"));
        assert_eq!(slab.path(root), Path::new("/workspace"));
        assert_eq!(
            slab.path(sub),
            Path::new("/workspace").join("subsystems").as_path()
        );
        assert_eq!(
            slab.path(leaf),
            Path::new("/workspace")
                .join("subsystems")
                .join("main.omg")
                .as_path()
        );
        let root_only = slab.push_path(Path::new("/"));
        let under_root = slab.push_joined_child(root_only, OsStr::new("tmp"));
        assert_eq!(slab.path(under_root), Path::new("/tmp"));
    }

    #[test]
    fn contiguous_source_slab_reads_multiple_files_into_one_buffer() {
        let temp = TemporaryDirectory::create("contiguous-source-slab", false).unwrap();
        let payloads: [&[u8]; 3] = [b"alpha", b"", b"omega-source-payload"];
        for (index, payload) in payloads.iter().enumerate() {
            std::fs::write(temp.path().join(format!("file_{index}.omg")), payload).unwrap();
        }
        let dir = Dir::open_ambient_dir(temp.path(), ambient_authority()).unwrap();
        let total: usize = payloads.iter().map(|bytes| bytes.len()).sum();
        let mut builder =
            ContiguousSourceSlabBuilder::try_with_capacity(total, payloads.len()).unwrap();
        let mut ranges = Vec::new();
        for payload in &payloads {
            ranges.push(builder.reserve_entry(payload.len()).unwrap());
        }
        let mut options = OpenOptions::new();
        options.read(true).follow(FollowSymlinks::No);
        for (index, range) in ranges.iter().enumerate() {
            let mut file = dir
                .open_with(format!("file_{index}.omg"), &options)
                .unwrap();
            let outcome = read_file_exact_into_slice(
                &mut file,
                &mut builder.as_mut_bytes()[range.as_usize_range()],
            )
            .unwrap();
            assert_eq!(outcome, ReadExactOutcome::Complete);
        }
        let slab = builder.freeze();
        assert_eq!(slab.len(), 3);
        assert_eq!(slab.total_bytes(), total);
        for (index, expected) in payloads.iter().enumerate() {
            assert_eq!(slab.bytes_at(index), *expected);
            assert_eq!(slab.slice(index).as_ref(), *expected);
        }
    }

    #[test]
    fn workspace_source_slab_packs_parallel_reads_and_promotes_utf8_zero_copy() {
        let temp = TemporaryDirectory::create("workspace-source-slab", false).unwrap();
        let large_text: String = "public machine item() {}\n".repeat(4000);
        std::fs::write(temp.path().join("empty.omg"), b"").unwrap();
        std::fs::write(temp.path().join("utf8.omg"), large_text.as_bytes()).unwrap();
        std::fs::write(temp.path().join("binary.bin"), [0xff, 0xfe, 0x00, 0x01]).unwrap();
        let dir = Dir::open_ambient_dir(temp.path(), ambient_authority()).unwrap();
        let mut options = OpenOptions::new();
        options.read(true).follow(FollowSymlinks::No);

        let mut slab = WorkspaceSourceSlab::new();
        let lengths = [0usize, large_text.len(), 4];
        let slots = slab.reserve_batch(&lengths).unwrap();
        assert_eq!(slab.chunk_count(), 1);

        let names = ["empty.omg", "utf8.omg", "binary.bin"];
        let mut jobs: Vec<(Option<SlabWriteSlot>, &str, Option<SlabBytes>)> = slots
            .into_iter()
            .zip(names)
            .map(|(slot, name)| (Some(slot), name, None))
            .collect();
        let mut pool = ScopedWorkerPool::new(4);
        pool.run_scoped_mut(&mut jobs, &|_index, job| {
            let mut file = dir.open_with(job.1, &options).unwrap();
            let slot = job.0.take().unwrap();
            let SlabReadOutcome::Complete(bytes) =
                slot.read_exact_from_file(&mut file, true).unwrap()
            else {
                panic!("expected complete slab read");
            };
            job.2 = Some(bytes);
        });

        let empty_bytes = jobs[0].2.take().unwrap();
        let utf8_bytes = jobs[1].2.take().unwrap();
        let bin_bytes = jobs[2].2.take().unwrap();

        assert!(empty_bytes.ptr_eq(&SlabBytes::empty()));
        assert_eq!(empty_bytes.try_into_str().unwrap().as_str(), "");

        // Zero-copy UTF-8 promotion keeps the exact slab pointer and Arc backing.
        let utf8_ptr = utf8_bytes.as_ptr();
        assert_eq!(utf8_bytes.utf8_valid_cached(), Some(true));
        let utf8_str = utf8_bytes.clone().try_into_str().unwrap();
        assert_eq!(utf8_str.as_str(), large_text.as_str());
        assert_eq!(utf8_str.as_ptr(), utf8_ptr);
        assert!(utf8_str.as_slab_bytes().ptr_eq(&utf8_bytes));
        assert!(utf8_bytes.shares_slab(&bin_bytes));

        // Non-UTF-8 fails closed cleanly.
        assert_eq!(bin_bytes.utf8_valid_cached(), Some(false));
        assert!(bin_bytes.try_into_str().is_err());

        // Size change detection on standalone and workspace reads.
        let mut short_file = dir.open_with("binary.bin", &options).unwrap();
        assert!(matches!(
            read_file_exact_into_slab(&mut short_file, 8, false).unwrap(),
            SlabReadOutcome::SizeChanged
        ));
        let mut grown_file = dir.open_with("binary.bin", &options).unwrap();
        assert!(matches!(
            slab.read_file_exact(&mut grown_file, 0, true).unwrap(),
            SlabReadOutcome::SizeChanged
        ));

        // Wire compatibility: SlabBytes/SlabStr encode identically to Arc<[u8]>/Arc<str>.
        let limits = record_storage::RecordLimits::default();
        let encoded_bytes = record_storage::encode(&utf8_bytes, limits).unwrap();
        let encoded_arc_bytes =
            record_storage::encode(&Arc::<[u8]>::from(large_text.as_bytes()), limits).unwrap();
        assert_eq!(encoded_bytes, encoded_arc_bytes);
        let decoded_bytes: SlabBytes = record_storage::decode(&encoded_bytes, limits).unwrap();
        assert_eq!(decoded_bytes, utf8_bytes);

        let encoded_str = record_storage::encode(&utf8_str, limits).unwrap();
        let encoded_arc_str =
            record_storage::encode(&Arc::<str>::from(large_text.as_str()), limits).unwrap();
        assert_eq!(encoded_str, encoded_arc_str);
        let decoded_str: SlabStr = record_storage::decode(&encoded_str, limits).unwrap();
        assert_eq!(decoded_str, utf8_str);
    }

    #[test]
    fn scoped_worker_pool_runs_repeated_batches_without_missing_or_duplicating_items() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        let mut pool = ScopedWorkerPool::new(4);
        for batch_size in [0usize, 1, 7, 64, 257] {
            let hits: Vec<AtomicUsize> = (0..batch_size).map(|_| AtomicUsize::new(0)).collect();
            pool.run_scoped(batch_size, &|index| {
                hits[index].fetch_add(1, Ordering::Relaxed);
            });
            for (index, slot) in hits.iter().enumerate() {
                assert_eq!(
                    slot.load(Ordering::Relaxed),
                    1,
                    "item {index} in batch {batch_size}"
                );
            }
        }
    }
}
