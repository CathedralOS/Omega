// Contiguous byte and path slabs (`ContiguousSourceSlab`, `WorkspacePathSlab`)
// plus direct zero-copy single-read file loaders (`read_file_exact_into_slice`,
// `read_file_into_shared_payload`) for workspace source acquisition.
//
// We eliminate intermediate per-file `Vec<u8>`, `String`, `OsString`, and 64 KiB
// copy-chunk buffers:
// - `WorkspacePathSlab` stores all workspace directory names, file names, and
//   canonical path bytes in one contiguous `Vec<u8>` indexed by dense 8-byte
//   `ByteRange` handles.
// - `ContiguousSourceSlab` stores batched file payloads in one pre-sized byte
//   buffer frozen with `Arc::new` (O(1), zero copy) and addressed by flat
//   `SlabRange` `(offset, length)` records.
// - `read_file_into_shared_payload` allocates an `Arc<[u8]>` directly via
//   `Arc::new_uninit_slice`, reads the file straight from its OS descriptor in
//   one `read()` / `ReadFile` call without pre-zeroing or copy chunks, and
//   promotes valid UTF-8 buffers to `Arc<str>` in O(1) without copying.

use std::ffi::OsStr;
use std::io;
use std::mem::MaybeUninit;
use std::ops::Deref;
use std::path::Path;
use std::sync::{Arc, OnceLock};

use crate::capability::fs::File as CapabilityFile;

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

/// Builder that pre-sizes one contiguous byte buffer for a batch of workspace
/// files so parallel workers can read directly into disjoint mutable slices.
pub struct ContiguousSourceSlabBuilder {
    bytes: Vec<u8>,
    ranges: Vec<SlabRange>,
}

impl ContiguousSourceSlabBuilder {
    pub fn try_with_capacity(total_bytes: usize, file_count: usize) -> io::Result<Self> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(total_bytes).map_err(|_| {
            io::Error::new(io::ErrorKind::OutOfMemory, "cannot reserve source slab")
        })?;
        let mut ranges = Vec::new();
        ranges.try_reserve_exact(file_count).map_err(|_| {
            io::Error::new(
                io::ErrorKind::OutOfMemory,
                "cannot reserve source slab range table",
            )
        })?;
        Ok(Self { bytes, ranges })
    }

    /// Reserve `len` bytes in the contiguous buffer and record its flat range.
    pub fn reserve_entry(&mut self, len: usize) -> io::Result<SlabRange> {
        let offset = u64::try_from(self.bytes.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "source slab offset overflow")
        })?;
        let len_u32 = u32::try_from(len)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "source file exceeds u32"))?;
        self.bytes.resize(self.bytes.len() + len, 0);
        let range = SlabRange {
            offset,
            len: len_u32,
        };
        self.ranges.push(range);
        Ok(range)
    }

    #[inline]
    pub fn as_mut_bytes(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    #[inline]
    pub fn ranges(&self) -> &[SlabRange] {
        &self.ranges
    }

    /// Freeze the contiguous buffer into an `Arc<Vec<u8>>` in O(1) without copying.
    pub fn freeze(self) -> ContiguousSourceSlab {
        ContiguousSourceSlab {
            storage: Arc::new(self.bytes),
            ranges: self.ranges.into_boxed_slice(),
        }
    }
}

/// Frozen contiguous workspace source byte slab addressed by dense `SlabRange`s.
#[derive(Clone, Debug)]
pub struct ContiguousSourceSlab {
    storage: Arc<Vec<u8>>,
    ranges: Box<[SlabRange]>,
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
        self.storage.len()
    }

    #[inline]
    pub fn slice(&self, index: usize) -> SlabBytes {
        let range = self.ranges[index];
        SlabBytes::from_range(Arc::clone(&self.storage), range)
    }

    #[inline]
    pub fn bytes_at(&self, index: usize) -> &[u8] {
        &self.storage[self.ranges[index].as_usize_range()]
    }
}

/// Zero-copy shared view into a `ContiguousSourceSlab`.
#[derive(Clone)]
pub struct SlabBytes {
    storage: Arc<Vec<u8>>,
    offset: usize,
    len: usize,
}

impl SlabBytes {
    fn empty_storage() -> Arc<Vec<u8>> {
        static EMPTY: OnceLock<Arc<Vec<u8>>> = OnceLock::new();
        Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
    }

    pub fn empty() -> Self {
        Self {
            storage: Self::empty_storage(),
            offset: 0,
            len: 0,
        }
    }

    pub fn from_range(storage: Arc<Vec<u8>>, range: SlabRange) -> Self {
        if range.len == 0 {
            return Self::empty();
        }
        let offset = range.offset as usize;
        let len = range.len as usize;
        assert!(offset.saturating_add(len) <= storage.len());
        Self {
            storage,
            offset,
            len,
        }
    }
}

impl Deref for SlabBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        &self.storage[self.offset..self.offset + self.len]
    }
}

impl AsRef<[u8]> for SlabBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl std::fmt::Debug for SlabBytes {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_ref(), formatter)
    }
}

impl PartialEq for SlabBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.storage, &other.storage)
            && self.offset == other.offset
            && self.len == other.len)
            || self.as_ref() == other.as_ref()
    }
}

impl Eq for SlabBytes {}

/// Outcome of reading an exact expected byte count from an opened file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadExactOutcome {
    Complete,
    UnexpectedEof,
}

/// Shared file payload allocated once straight from the OS descriptor.
#[derive(Debug, Clone)]
pub enum SharedFilePayload {
    Text(Arc<str>),
    Bytes(Arc<[u8]>),
}

impl SharedFilePayload {
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Text(text) => text.as_bytes(),
            Self::Bytes(bytes) => bytes,
        }
    }
}

/// Outcome of `read_file_into_shared_payload`.
#[derive(Debug)]
pub enum SharedFileReadOutcome {
    Complete(SharedFilePayload),
    SizeChanged,
}

fn empty_shared_text() -> Arc<str> {
    static EMPTY_TEXT: OnceLock<Arc<str>> = OnceLock::new();
    Arc::clone(EMPTY_TEXT.get_or_init(|| Arc::from("")))
}

fn empty_shared_bytes() -> Arc<[u8]> {
    static EMPTY_BYTES: OnceLock<Arc<[u8]>> = OnceLock::new();
    Arc::clone(EMPTY_BYTES.get_or_init(|| Arc::from(&[][..])))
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

/// Allocate the final shared `Arc` once (`Arc::new_uninit_slice`), read the
/// file straight from its OS descriptor into that buffer in one `read()` call
/// (zero intermediate `Vec<u8>`, `String`, or copy chunk), and promote valid
/// UTF-8 files to `Arc<str>` in O(1) without copying.
pub fn read_file_into_shared_payload(
    file: &mut CapabilityFile,
    expected_len: usize,
    expect_utf8: bool,
) -> io::Result<SharedFileReadOutcome> {
    if expected_len == 0 {
        // Probe one byte on the stack so a file that grew from 0 bytes before
        // reading is immediately detected without allocating.
        let mut probe = [0u8; 1];
        let count = read_into_slice_once(file, &mut probe)?;
        if count > 0 {
            return Ok(SharedFileReadOutcome::SizeChanged);
        }
        return Ok(SharedFileReadOutcome::Complete(if expect_utf8 {
            SharedFilePayload::Text(empty_shared_text())
        } else {
            SharedFilePayload::Bytes(empty_shared_bytes())
        }));
    }

    let mut buffer: Arc<[MaybeUninit<u8>]> = Arc::new_uninit_slice(expected_len);
    let destination = Arc::get_mut(&mut buffer).expect("fresh Arc is uniquely owned");
    let mut filled = 0usize;
    while filled < expected_len {
        let count = read_into_uninit_once(file, &mut destination[filled..])?;
        if count == 0 {
            return Ok(SharedFileReadOutcome::SizeChanged);
        }
        filled += count;
    }

    // SAFETY: The loop above verified `filled == expected_len`, and every
    // `read_into_uninit_once` call initialized `count` bytes starting at `filled`.
    let shared_bytes: Arc<[u8]> = unsafe { buffer.assume_init() };
    if expect_utf8 && std::str::from_utf8(&shared_bytes).is_ok() {
        let raw_bytes: *const [u8] = Arc::into_raw(shared_bytes);
        // SAFETY: `ArcInner<[u8]>` and `ArcInner<str>` share identical layout
        // and fat-pointer byte-length metadata, `raw_bytes` came from
        // `Arc::into_raw`, and `std::str::from_utf8` just proved valid UTF-8.
        let shared_text: Arc<str> = unsafe { Arc::from_raw(raw_bytes as *const str) };
        Ok(SharedFileReadOutcome::Complete(SharedFilePayload::Text(
            shared_text,
        )))
    } else {
        Ok(SharedFileReadOutcome::Complete(SharedFilePayload::Bytes(
            shared_bytes,
        )))
    }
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
    fn shared_payload_loader_reads_empty_utf8_binary_large_and_detects_size_change() {
        let temp = TemporaryDirectory::create("shared-payload-loader", false).unwrap();
        let large_text: String = "public machine item() {}\n".repeat(4000);
        std::fs::write(temp.path().join("empty.omg"), b"").unwrap();
        std::fs::write(temp.path().join("utf8.omg"), large_text.as_bytes()).unwrap();
        std::fs::write(temp.path().join("binary.omg"), [0xff, 0xfe, 0x00, 0x01]).unwrap();
        let dir = Dir::open_ambient_dir(temp.path(), ambient_authority()).unwrap();
        let mut options = OpenOptions::new();
        options.read(true).follow(FollowSymlinks::No);

        let mut empty_file = dir.open_with("empty.omg", &options).unwrap();
        let SharedFileReadOutcome::Complete(SharedFilePayload::Text(empty_text)) =
            read_file_into_shared_payload(&mut empty_file, 0, true).unwrap()
        else {
            panic!("expected empty shared text");
        };
        assert_eq!(&*empty_text, "");

        let mut utf8_file = dir.open_with("utf8.omg", &options).unwrap();
        let SharedFileReadOutcome::Complete(SharedFilePayload::Text(loaded_text)) =
            read_file_into_shared_payload(&mut utf8_file, large_text.len(), true).unwrap()
        else {
            panic!("expected shared UTF-8 text");
        };
        assert_eq!(&*loaded_text, large_text.as_str());
        // Verify zero-copy `Arc<str>` -> `Arc<[u8]>` roundtrip and drop safety.
        let as_bytes: Arc<[u8]> = Arc::clone(&loaded_text).into();
        assert!(std::ptr::eq(as_bytes.as_ref(), loaded_text.as_bytes()));
        drop(loaded_text);
        assert_eq!(as_bytes.as_ref(), large_text.as_bytes());
        drop(as_bytes);

        let mut binary_file = dir.open_with("binary.omg", &options).unwrap();
        let SharedFileReadOutcome::Complete(SharedFilePayload::Bytes(loaded_bytes)) =
            read_file_into_shared_payload(&mut binary_file, 4, true).unwrap()
        else {
            panic!("invalid UTF-8 must stay raw bytes");
        };
        assert_eq!(loaded_bytes.as_ref(), &[0xff, 0xfe, 0x00, 0x01]);

        // Truncated expectation detects size change cleanly.
        let mut short_file = dir.open_with("binary.omg", &options).unwrap();
        assert!(matches!(
            read_file_into_shared_payload(&mut short_file, 8, false).unwrap(),
            SharedFileReadOutcome::SizeChanged
        ));

        // 0-byte expectation on non-empty file detects growth cleanly.
        let mut grown_file = dir.open_with("binary.omg", &options).unwrap();
        assert!(matches!(
            read_file_into_shared_payload(&mut grown_file, 0, true).unwrap(),
            SharedFileReadOutcome::SizeChanged
        ));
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
