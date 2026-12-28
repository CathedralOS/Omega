//! Contiguous streaming source pool (`ProjectPool`) with persistent metadata,
//! retained declaration/contract bytes, and a 224 KiB refillable active source
//! window (growable on demand with zero hard caps).

#![forbid(unsafe_code)]

// Support module for `source_files`: sliding-window source stream pool with
// persistent metadata and retained declaration bytes.

use std::io::Read;

use crate::FileSet;

/// Default initial metadata region capacity (32 KiB).
pub const DEFAULT_META_CAPACITY: usize = 32 * 1024;
/// Default initial retained declaration/contract byte capacity (128 KiB).
pub const DEFAULT_RETAINED_CAPACITY: usize = 128 * 1024;
/// Active sliding source window fast-path size (224 KiB, matching Mark 3 `STREAM_WIN_CAP`).
pub const STREAM_WINDOW_BYTES: usize = 224 * 1024;
/// Preferred incremental refill chunk size (64 KiB, matching Mark 3 `STREAM_READ_CHUNK`).
pub const STREAM_READ_CHUNK_BYTES: usize = 64 * 1024;

/// Compact byte range into a [`ProjectPool`] region (`metadata` or `retained`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct PoolSpan {
    pub start: u32,
    pub len: u32,
}

impl PoolSpan {
    #[inline]
    pub const fn end(self) -> usize {
        self.start as usize + self.len as usize
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// One registered file inside [`ProjectPool`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PooledFileEntry {
    pub package_id: u16,
    pub path: PoolSpan,
    pub source_bytes: u64,
    pub deps: FileSet,
    pub scanned: bool,
}

/// One declaration/initializer/contract byte span retained out of a sliding
/// stream window before refill overwrites the window.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RetainedDeclaration {
    pub file_index: u32,
    pub file_byte_offset: u64,
    pub span: PoolSpan,
}

/// Sliding-window source pool with contiguous persistent metadata, retained
/// declaration bytes, and a reusable 224 KiB active stream window.
///
/// Unlike fixed-array pools, every backing buffer grows transparently when a
/// project or single declaration exceeds the default capacity (zero hard caps).
#[derive(Debug)]
pub struct ProjectPool {
    metadata: Vec<u8>,
    retained: Vec<u8>,
    window: Vec<u8>, // Always >= STREAM_READ_CHUNK_BYTES; invariant: window_consumed <= window_len <= window.len().
    window_len: usize,
    window_consumed: usize,
    active_file_index: Option<u32>,
    stream_file_offset: u64,
    total_source_bytes: u64,
    refill_count: u64,
    files: Vec<PooledFileEntry>,
    /// Lazy open-addressed linear-probing index mapping `(package_id, path)` to
    /// dense file index (`u32::MAX` = empty). Allocated only once `files.len()`
    /// exceeds `FILE_INDEX_LINEAR_THRESHOLD`.
    file_buckets: Vec<u32>, // Empty or a power of two so `hash & (len - 1)` indexes without modulo.
    retained_decls: Vec<RetainedDeclaration>,
}

const FILE_BUCKET_EMPTY: u32 = u32::MAX;
const FILE_INDEX_LINEAR_THRESHOLD: usize = 8;

// 64-bit FNV-1a over `(package_id, 0xff, path_bytes)`; the 0xff separator
// keeps package ID bytes distinct from path bytes.
#[inline]
fn hash_file_key(package_id: u16, path_bytes: &[u8]) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let prime: u64 = 0x0000_0100_0000_01b3;
    for byte in package_id.to_le_bytes() {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(prime);
    }
    hash ^= 0xff;
    hash = hash.wrapping_mul(prime);
    for &byte in path_bytes {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(prime);
    }
    hash as usize
}

impl Default for ProjectPool {
    fn default() -> Self {
        Self::new()
    }
}

impl ProjectPool {
    pub fn new() -> Self {
        Self::with_capacities(
            DEFAULT_META_CAPACITY,
            DEFAULT_RETAINED_CAPACITY,
            STREAM_WINDOW_BYTES,
        )
    }

    pub fn with_capacities(
        meta_capacity: usize,
        retained_capacity: usize,
        window_capacity: usize,
    ) -> Self {
        Self {
            metadata: Vec::with_capacity(meta_capacity),
            retained: Vec::with_capacity(retained_capacity),
            window: vec![0u8; window_capacity.max(STREAM_READ_CHUNK_BYTES)],
            window_len: 0,
            window_consumed: 0,
            active_file_index: None,
            stream_file_offset: 0,
            total_source_bytes: 0,
            refill_count: 0,
            files: Vec::new(),
            file_buckets: Vec::new(),
            retained_decls: Vec::new(),
        }
    }

    /// Registers `(package_id, path)` in persistent metadata, returning its
    /// dense file index (deduplicating repeated registrations in O(1) expected
    /// time once the file count exceeds `FILE_INDEX_LINEAR_THRESHOLD`).
    pub fn register_file(&mut self, package_id: u16, path: &str) -> u32 {
        let path_bytes = path.as_bytes();
        let path_len = u32::try_from(path_bytes.len()).expect("path length exceeds u32");
        if self.file_buckets.is_empty() {
            for (index, entry) in self.files.iter().enumerate() {
                if entry.package_id == package_id
                    && entry.path.len == path_len
                    && self.metadata_bytes(entry.path) == path_bytes
                {
                    return index as u32;
                }
            }
            let index = self.push_file_entry(package_id, path_bytes, path_len);
            if self.files.len() > FILE_INDEX_LINEAR_THRESHOLD {
                self.grow_file_buckets();
            }
            return index;
        }

        let hash = hash_file_key(package_id, path_bytes);
        let mask = self.file_buckets.len() - 1;
        let mut slot = hash & mask;
        loop {
            let candidate = self.file_buckets[slot];
            if candidate == FILE_BUCKET_EMPTY {
                let index = self.push_file_entry(package_id, path_bytes, path_len);
                // Rehash past 70% load factor using integer multiply to avoid division.
                if self.files.len() * 10 > self.file_buckets.len() * 7 {
                    self.grow_file_buckets();
                } else {
                    self.file_buckets[slot] = index;
                }
                return index;
            }
            let entry = &self.files[candidate as usize];
            if entry.package_id == package_id
                && entry.path.len == path_len
                && self.metadata_bytes(entry.path) == path_bytes
            {
                return candidate;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn push_file_entry(&mut self, package_id: u16, path_bytes: &[u8], len: u32) -> u32 {
        let start = u32::try_from(self.metadata.len()).expect("metadata region exceeds u32");
        self.metadata.extend_from_slice(path_bytes);
        let index = u32::try_from(self.files.len()).expect("file count exceeds u32");
        self.files.push(PooledFileEntry {
            package_id,
            path: PoolSpan { start, len },
            source_bytes: 0,
            deps: FileSet::new(),
            scanned: false,
        });
        index
    }

    fn grow_file_buckets(&mut self) {
        let new_capacity = (self.file_buckets.len() * 2).max(32);
        let mut new_buckets = vec![FILE_BUCKET_EMPTY; new_capacity];
        let mask = new_capacity - 1;
        for (index, entry) in self.files.iter().enumerate() {
            let path_bytes = &self.metadata[entry.path.start as usize..entry.path.end()];
            let mut slot = hash_file_key(entry.package_id, path_bytes) & mask;
            while new_buckets[slot] != FILE_BUCKET_EMPTY {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = index as u32;
        }
        self.file_buckets = new_buckets;
    }

    #[inline]
    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    #[inline]
    pub fn file(&self, file_index: u32) -> Option<&PooledFileEntry> {
        self.files.get(file_index as usize)
    }

    #[inline]
    pub fn file_mut(&mut self, file_index: u32) -> Option<&mut PooledFileEntry> {
        self.files.get_mut(file_index as usize)
    }

    #[inline]
    pub fn metadata_bytes(&self, span: PoolSpan) -> &[u8] {
        &self.metadata[span.start as usize..span.end()]
    }

    #[inline]
    pub fn metadata_str(&self, span: PoolSpan) -> &str {
        std::str::from_utf8(self.metadata_bytes(span)).unwrap_or("")
    }

    #[inline]
    pub fn retained_bytes(&self, span: PoolSpan) -> &[u8] {
        &self.retained[span.start as usize..span.end()]
    }

    #[inline]
    pub fn retained_declarations(&self) -> &[RetainedDeclaration] {
        &self.retained_decls
    }

    #[inline]
    pub fn total_source_bytes(&self) -> u64 {
        self.total_source_bytes
    }

    #[inline]
    pub fn refill_count(&self) -> u64 {
        self.refill_count
    }

    #[inline]
    pub fn window_capacity(&self) -> usize {
        self.window.len()
    }

    #[inline]
    pub fn stream_file_offset(&self) -> u64 {
        self.stream_file_offset
    }

    /// Starts streaming a registered file into the reusable active window.
    pub fn begin_stream(&mut self, file_index: u32) {
        self.active_file_index = Some(file_index);
        self.window_len = 0;
        self.window_consumed = 0;
        self.stream_file_offset = 0;
    }

    /// Returns the unconsumed bytes currently live in the active sliding window.
    #[inline]
    pub fn active_window(&self) -> &[u8] {
        &self.window[self.window_consumed..self.window_len]
    }

    /// Advances the active window cursor by `byte_count` consumed bytes.
    #[inline]
    pub fn consume(&mut self, byte_count: usize) {
        let available = self.window_len.saturating_sub(self.window_consumed);
        let step = byte_count.min(available);
        self.window_consumed += step;
        self.stream_file_offset += step as u64;
        if self.window_consumed == self.window_len {
            self.window_consumed = 0;
            self.window_len = 0;
        }
    }

    fn compact_and_prepare_refill(&mut self, min_free_bytes: usize) {
        if self.window_consumed > 0 {
            let remaining = self.window_len - self.window_consumed;
            if remaining > 0 {
                self.window
                    .copy_within(self.window_consumed..self.window_len, 0);
            }
            self.window_len = remaining;
            self.window_consumed = 0;
        }
        let free = self.window.len().saturating_sub(self.window_len);
        if free < min_free_bytes {
            // Grow transparently when an unconsumed single declaration exceeds 224 KiB.
            let needed = self.window_len + min_free_bytes;
            let next_cap = self.window.len().saturating_mul(2).max(needed);
            self.window.resize(next_cap, 0);
        }
    }

    /// Compacts unconsumed bytes and reads up to `STREAM_READ_CHUNK_BYTES`
    /// (64 KiB) from `reader` into the sliding window.
    pub fn refill_window<R: Read>(&mut self, reader: &mut R) -> std::io::Result<usize> {
        self.compact_and_prepare_refill(STREAM_READ_CHUNK_BYTES);
        let free = self.window.len() - self.window_len;
        let to_read = free.min(STREAM_READ_CHUNK_BYTES);
        let read_bytes =
            reader.read(&mut self.window[self.window_len..self.window_len + to_read])?;
        if read_bytes > 0 {
            self.window_len += read_bytes;
            self.total_source_bytes += read_bytes as u64;
            self.refill_count += 1;
            if let Some(file_index) = self.active_file_index
                && let Some(entry) = self.files.get_mut(file_index as usize)
            {
                entry.source_bytes += read_bytes as u64;
            }
        }
        Ok(read_bytes)
    }

    /// Streams up to `STREAM_READ_CHUNK_BYTES` from `source` at `*cursor` into
    /// the sliding window without syscalls.
    pub fn refill_from_slice(&mut self, source: &[u8], cursor: &mut usize) -> usize {
        if *cursor >= source.len() {
            return 0;
        }
        self.compact_and_prepare_refill(STREAM_READ_CHUNK_BYTES);
        let available = source.len() - *cursor;
        let free = self.window.len() - self.window_len;
        let to_copy = available.min(free).min(STREAM_READ_CHUNK_BYTES);
        self.window[self.window_len..self.window_len + to_copy]
            .copy_from_slice(&source[*cursor..*cursor + to_copy]);
        *cursor += to_copy;
        self.window_len += to_copy;
        self.total_source_bytes += to_copy as u64;
        self.refill_count += 1;
        if let Some(file_index) = self.active_file_index
            && let Some(entry) = self.files.get_mut(file_index as usize)
        {
            entry.source_bytes += to_copy as u64;
        }
        to_copy
    }

    /// Copies declaration/initializer/contract byte spans `(rel_start, rel_len)`
    /// relative to [`Self::active_window`] into persistent `retained` storage
    /// before the active window slides forward.
    pub fn retain_stream_declarations(
        &mut self,
        file_index: u32,
        relative_spans: &[(usize, usize)],
    ) -> usize {
        let mut retained_count = 0usize;
        let window_start = self.window_consumed;
        let window_end = self.window_len;
        for &(rel_start, rel_len) in relative_spans {
            let abs_start = window_start.saturating_add(rel_start);
            let abs_end = abs_start.saturating_add(rel_len);
            if abs_end > window_end {
                continue;
            }
            let start = u32::try_from(self.retained.len()).expect("retained region exceeds u32");
            let len = u32::try_from(rel_len).expect("retained span exceeds u32");
            self.retained
                .extend_from_slice(&self.window[abs_start..abs_end]);
            self.retained_decls.push(RetainedDeclaration {
                file_index,
                file_byte_offset: self.stream_file_offset + rel_start as u64,
                span: PoolSpan { start, len },
            });
            retained_count += 1;
        }
        retained_count
    }

    /// Marks the active file as scanned.
    pub fn finish_stream(&mut self) {
        if let Some(file_index) = self.active_file_index
            && let Some(entry) = self.files.get_mut(file_index as usize)
        {
            entry.scanned = true;
        }
        self.active_file_index = None;
        self.window_len = 0;
        self.window_consumed = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sliding_window_streams_multi_megabyte_input_in_bounded_224k_window() {
        let mut pool = ProjectPool::new();
        let f0 = pool.register_file(0, "src/alpha.omg");
        let f0_dup = pool.register_file(0, "src/alpha.omg");
        let f1 = pool.register_file(1, "src/beta.omg");
        assert_eq!(f0, f0_dup);
        assert_ne!(f0, f1);
        assert_eq!(
            pool.metadata_str(pool.file(f0).unwrap().path),
            "src/alpha.omg"
        );

        // Build a 1 MiB synthetic source stream (>> 224 KiB window).
        let line = b"machine step(value: u64) -> u64 { value + 1 }\n";
        let mut source = Vec::with_capacity(1024 * 1024 + line.len());
        while source.len() < 1024 * 1024 {
            source.extend_from_slice(line);
        }

        pool.begin_stream(f0);
        let mut cursor = 0usize;
        let mut retained_total = 0usize;
        loop {
            let loaded = pool.refill_from_slice(&source, &mut cursor);
            if loaded == 0 && pool.active_window().is_empty() {
                break;
            }
            // Retain the first 12 bytes of each window as a mock declaration header.
            if pool.active_window().len() >= 12 {
                retained_total += pool.retain_stream_declarations(f0, &[(0, 12)]);
            }
            let consume_len = pool.active_window().len();
            pool.consume(consume_len);
        }
        pool.finish_stream();

        assert_eq!(pool.window_capacity(), STREAM_WINDOW_BYTES);
        assert_eq!(pool.total_source_bytes(), source.len() as u64);
        assert!(pool.refill_count() >= 16);
        assert_eq!(pool.retained_declarations().len(), retained_total);
        assert!(pool.file(f0).unwrap().scanned);
        for declaration in pool.retained_declarations() {
            assert_eq!(pool.retained_bytes(declaration.span).len(), 12);
        }
    }

    #[test]
    fn oversized_unconsumed_declaration_grows_window_without_hard_cap() {
        let mut pool = ProjectPool::new();
        let file_id = pool.register_file(0, "src/huge.omg");
        let huge = vec![b'x'; STREAM_WINDOW_BYTES + STREAM_READ_CHUNK_BYTES];
        pool.begin_stream(file_id);
        let mut cursor = 0usize;
        while cursor < huge.len() {
            let n = pool.refill_from_slice(&huge, &mut cursor);
            assert!(n > 0);
        }
        assert_eq!(pool.active_window().len(), huge.len());
        assert!(pool.window_capacity() >= huge.len());
    }

    #[test]
    fn register_file_deduplicates_across_linear_and_indexed_thresholds() {
        let mut pool = ProjectPool::new();
        for idx in 0..FILE_INDEX_LINEAR_THRESHOLD {
            let path = format!("src/file_{idx}.omg");
            let id = pool.register_file(0, &path);
            assert_eq!(id, idx as u32);
            assert!(pool.file_buckets.is_empty());
            assert_eq!(pool.register_file(0, &path), id);
        }

        // Cross the threshold and insert 500 distinct files across two packages.
        for idx in FILE_INDEX_LINEAR_THRESHOLD..256 {
            let path = format!("src/file_{idx}.omg");
            let id_pkg0 = pool.register_file(0, &path);
            let id_pkg1 = pool.register_file(1, &path);
            assert_ne!(id_pkg0, id_pkg1);
            assert_eq!(pool.register_file(0, &path), id_pkg0);
            assert_eq!(pool.register_file(1, &path), id_pkg1);
        }
        assert!(!pool.file_buckets.is_empty());
        // Re-verify earlier linear-phase files are indexed after promotion.
        for idx in 0..FILE_INDEX_LINEAR_THRESHOLD {
            let path = format!("src/file_{idx}.omg");
            assert_eq!(pool.register_file(0, &path), idx as u32);
        }
    }

    #[test]
    #[ignore]
    fn project_pool_streaming_benchmark() {
        // Stream 16 files x 512 KiB = 8 MiB total, retaining 128 B/window.
        let file_bytes = vec![b'a'; 512 * 1024];
        let mut whole_samples = Vec::with_capacity(5);
        let mut pool_samples = Vec::with_capacity(5);
        let mut checksum = 0usize;

        for _ in 0..5 {
            // Baseline: allocate one Vec<u8> per file (8 MiB peak live memory).
            let start = std::time::Instant::now();
            let mut held: Vec<Vec<u8>> = Vec::with_capacity(16);
            for _ in 0..16 {
                let copy = file_bytes.clone();
                checksum ^= copy[0] as usize;
                held.push(copy);
            }
            let whole_peak: usize = held.iter().map(Vec::capacity).sum();
            checksum ^= whole_peak;
            drop(held);
            whole_samples.push(start.elapsed().as_micros());

            // ProjectPool: stream all 16 files through one reused 224 KiB window.
            let start = std::time::Instant::now();
            let mut pool = ProjectPool::new();
            for idx in 0..16u16 {
                let fid = pool.register_file(idx, "src/unit.omg");
                pool.begin_stream(fid);
                let mut cursor = 0usize;
                while pool.refill_from_slice(&file_bytes, &mut cursor) > 0 {
                    pool.retain_stream_declarations(fid, &[(0, 128)]);
                    let n = pool.active_window().len();
                    checksum ^= pool.active_window()[0] as usize;
                    pool.consume(n);
                }
                pool.finish_stream();
            }
            let pool_peak = pool.window_capacity();
            checksum ^= pool_peak;
            pool_samples.push(start.elapsed().as_micros());
        }
        whole_samples.sort_unstable();
        pool_samples.sort_unstable();
        eprintln!(
            "project_pool_streaming_benchmark (8 MiB / 16 files): whole_alloc={}us (peak=8192KiB) pool_stream={}us (peak={}KiB, {:.1}x smaller window) checksum={}",
            whole_samples[2],
            pool_samples[2],
            STREAM_WINDOW_BYTES / 1024,
            (8192.0 * 1024.0) / STREAM_WINDOW_BYTES as f64,
            checksum
        );
    }
}
