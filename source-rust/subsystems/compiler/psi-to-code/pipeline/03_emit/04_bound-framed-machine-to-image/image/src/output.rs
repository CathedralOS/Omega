// Emitter output carriers (`ImageBytes`, `SharedLibraryOutput`, `ExecutableImageOutput`,
// and `EmittedImageOutput`) handed off from container writers to downstream verification.

use std::fmt;
use std::ops::{Bound, Deref, RangeBounds};
use std::sync::Arc;

/// Reference-counted immutable byte buffer supporting O(1) zero-copy cloning
/// and O(1) zero-copy sub-slicing (`slice`).
#[derive(Clone)]
pub struct ImageBytes {
    backing: ImageBytesBacking,
    start: usize, // Inclusive byte offset into `backing`; invariant: `start <= end <= backing.len()`.
    end: usize,   // Exclusive byte offset into `backing`.
}

#[derive(Clone)]
enum ImageBytesBacking {
    #[cfg(unix)]
    Mapped(Arc<crate::mapped::MappedImage>),
    /// Anonymous RAM image produced by `OutputBuffer` and installable via one
    /// sequential staging-file write and atomic rename.
    Ram(Arc<Vec<u8>>),
    // Keep the writer's allocation. Converting a Vec to Arc<[u8]> copies every byte.
    Owned(Arc<Vec<u8>>),
    Static(&'static [u8]),
}

fn hash_bytes_parallel(bytes: &[u8]) -> wire::crypto::blake3::Hash {
    use wire::crypto::blake3::{CHUNK_LEN_BYTES, Hasher, hash, hash_full_chunks_range};
    use worker_budget::prelude::*;

    let workers = worker_budget::current_workers();
    if bytes.len() < 128 * 1024 || workers <= 1 {
        return hash(bytes);
    }
    let full_chunks = (bytes.len() - 1) / CHUNK_LEN_BYTES;
    if full_chunks < workers * 4 {
        return hash(bytes);
    }
    let chunks_per_worker = full_chunks.div_ceil(workers);
    let mut chaining_values = vec![[0u32; 8]; full_chunks];
    chaining_values
        .par_chunks_mut(chunks_per_worker)
        .enumerate()
        .for_each(|(slice_index, out_chaining_values)| {
            let chunk_start = slice_index * chunks_per_worker;
            let byte_start = chunk_start * CHUNK_LEN_BYTES;
            let byte_end = byte_start + out_chaining_values.len() * CHUNK_LEN_BYTES;
            hash_full_chunks_range(
                &bytes[byte_start..byte_end],
                chunk_start as u64,
                out_chaining_values,
            );
        });
    let mut hasher = Hasher::new();
    hasher.add_full_chunk_chaining_values(&chaining_values);
    hasher.update(&bytes[full_chunks * CHUNK_LEN_BYTES..]);
    hasher.finalize()
}

/// A fixed-size commitment allows post-installation verification after
/// every view of the private staging file has been retired.
pub struct ImageCommitment {
    length: usize,
    digest: wire::crypto::blake3::Hash,
}

impl ImageCommitment {
    fn from_bytes(bytes: &[u8]) -> Self {
        Self {
            length: bytes.len(),
            digest: hash_bytes_parallel(bytes),
        }
    }

    pub fn verify(&self, path: &std::path::Path) -> Result<(), String> {
        use std::io::Read;
        let verify = || -> std::io::Result<bool> {
            let metadata = path.symlink_metadata()?;
            if !metadata.is_file() || metadata.len() != self.length as u64 {
                return Ok(false);
            }
            let mut file = std::fs::File::open(path)?;
            let mut digest = wire::crypto::blake3::Hasher::new();
            let mut buffer = [0; 65536];
            let mut remaining = self.length;
            while remaining > 0 {
                let count = remaining.min(buffer.len());
                file.read_exact(&mut buffer[..count])?;
                digest.update(&buffer[..count]);
                remaining -= count;
            }
            Ok(file.read(&mut buffer[..1])? == 0 && digest.finalize() == self.digest)
        };
        match verify() {
            Ok(true) => Ok(()),
            Ok(false) => Err(format!("installed image differs from {}", path.display())),
            Err(error) => Err(format!("failed to verify {}: {error}", path.display())),
        }
    }
}

impl ImageBytes {
    #[cfg(unix)]
    pub(crate) fn mapped(image: crate::mapped::MappedImage) -> Self {
        Self {
            start: 0,
            end: image.bytes().len(),
            backing: ImageBytesBacking::Mapped(Arc::new(image)),
        }
    }

    pub(crate) fn ram(bytes: Vec<u8>) -> Self {
        let byte_count = bytes.len();
        Self {
            start: 0,
            end: byte_count,
            backing: ImageBytesBacking::Ram(Arc::new(bytes)),
        }
    }

    /// Install only a complete, uniquely held image. In particular, a caller
    /// cannot expose the file while any validator holds a slice of its bytes.
    pub fn install(
        self,
        destination: &std::path::Path,
        executable: bool,
    ) -> Result<ImageCommitment, String> {
        let commitment = match self.backing {
            ImageBytesBacking::Ram(bytes) => {
                if self.start != 0 || self.end != bytes.len() {
                    return Err("publication requires the entire image".into());
                }
                let bytes = Arc::try_unwrap(bytes).map_err(|_| "image still has live readers")?;
                let commitment = ImageCommitment::from_bytes(&bytes);
                crate::mapped::install_ram_bytes(&bytes, destination, executable).map_err(
                    |error| format!("failed to install {}: {error}", destination.display()),
                )?;
                commitment
            }
            #[cfg(unix)]
            ImageBytesBacking::Mapped(image) => {
                if self.start != 0 || self.end != image.bytes().len() {
                    return Err("publication requires the entire mapped image".into());
                }
                let image = Arc::try_unwrap(image).map_err(|_| "image still has live readers")?;
                let commitment = ImageCommitment::from_bytes(image.bytes());
                image.install(destination, executable).map_err(|error| {
                    format!("failed to install {}: {error}", destination.display())
                })?;
                commitment
            }
            ImageBytesBacking::Owned(_) | ImageBytesBacking::Static(_) => {
                return Err("publication requires an emitted image buffer".into());
            }
        };
        if let Err(error) = commitment.verify(destination) {
            let _ = std::fs::remove_file(destination);
            return Err(error);
        }
        Ok(commitment)
    }

    pub const fn new() -> Self {
        Self::from_static(&[])
    }

    pub const fn from_static(bytes: &'static [u8]) -> Self {
        Self {
            backing: ImageBytesBacking::Static(bytes),
            start: 0,
            end: bytes.len(),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        let full: &[u8] = match &self.backing {
            #[cfg(unix)]
            ImageBytesBacking::Mapped(image) => image.bytes(),
            ImageBytesBacking::Ram(bytes) | ImageBytesBacking::Owned(bytes) => bytes,
            ImageBytesBacking::Static(slice) => slice,
        };
        &full[self.start..self.end]
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.end - self.start
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.start == self.end
    }

    /// Shortens the view in place to at most `len` bytes without copying.
    #[inline]
    pub fn truncate(&mut self, len: usize) {
        if len < self.len() {
            self.end = self.start + len;
        }
    }

    /// Returns a zero-copy sub-view sharing the same underlying buffer.
    pub fn slice(&self, range: impl RangeBounds<usize>) -> Self {
        let len = self.len();
        let begin = match range.start_bound() {
            Bound::Included(&n) => n,
            Bound::Excluded(&n) => n.checked_add(1).expect("slice start overflow"),
            Bound::Unbounded => 0,
        };
        let finish = match range.end_bound() {
            Bound::Included(&n) => n.checked_add(1).expect("slice end overflow"),
            Bound::Excluded(&n) => n,
            Bound::Unbounded => len,
        };
        assert!(
            begin <= finish && finish <= len,
            "ImageBytes::slice range {begin}..{finish} out of bounds for len {len}"
        );
        if begin == finish {
            return Self::new();
        }
        Self {
            backing: self.backing.clone(),
            start: self.start + begin,
            end: self.start + finish,
        }
    }
}

impl Default for ImageBytes {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for ImageBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsRef<[u8]> for ImageBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl From<crate::SectionBytes> for ImageBytes {
    fn from(bytes: crate::SectionBytes) -> Self {
        Self {
            start: 0,
            end: bytes.len(),
            backing: ImageBytesBacking::Owned(bytes.0),
        }
    }
}

impl From<Vec<u8>> for ImageBytes {
    fn from(bytes: Vec<u8>) -> Self {
        if bytes.is_empty() {
            return Self::new();
        }
        let byte_count = bytes.len();
        Self {
            backing: ImageBytesBacking::Owned(Arc::new(bytes)),
            start: 0,
            end: byte_count,
        }
    }
}

impl From<&'static [u8]> for ImageBytes {
    fn from(bytes: &'static [u8]) -> Self {
        Self::from_static(bytes)
    }
}

impl PartialEq for ImageBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        let left = self.as_slice();
        let right = other.as_slice();
        // Fast-path identical sub-views of the same backing buffer in O(1).
        (left.len() == right.len() && left.as_ptr() == right.as_ptr()) || left == right
    }
}

impl Eq for ImageBytes {}

impl PartialEq<[u8]> for ImageBytes {
    #[inline]
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u8]> for ImageBytes {
    #[inline]
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

impl PartialEq<Vec<u8>> for ImageBytes {
    #[inline]
    fn eq(&self, other: &Vec<u8>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl fmt::Debug for ImageBytes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), formatter)
    }
}

#[cfg(test)]
mod image_bytes_tests {
    use super::{ImageBytes, hash_bytes_parallel};

    #[test]
    fn slice_and_clone_share_underlying_buffer_without_copying() {
        let bytes = vec![10u8, 20, 30, 40, 50, 60];
        let writer_buffer = bytes.as_ptr();
        let original = ImageBytes::from(bytes);
        assert_eq!(writer_buffer, original.as_ptr());
        let cloned = original.clone();
        let sub = original.slice(2..5);
        assert_eq!(&*cloned, &[10, 20, 30, 40, 50, 60]);
        assert_eq!(&*sub, &[30, 40, 50]);
        assert_eq!(original.as_ptr(), cloned.as_ptr());
        assert_eq!(original.as_ptr().wrapping_add(2), sub.as_ptr());
        assert!(original.slice(3..3).is_empty());
    }

    #[test]
    fn parallel_commitment_hash_matches_serial_blake3_across_chunk_boundaries() {
        let sizes = [
            0usize,
            1,
            1023,
            1024,
            1025,
            128 * 1024 - 1,
            128 * 1024,
            128 * 1024 + 1,
            256 * 1024,
            300_000,
        ];
        for size in sizes {
            let bytes: Vec<u8> = (0..size)
                .map(|index| ((index.wrapping_mul(131) ^ (index >> 7)) & 0xff) as u8)
                .collect();
            assert_eq!(
                hash_bytes_parallel(&bytes),
                wire::crypto::blake3::hash(&bytes),
                "parallel commitment hash mismatch for size={size}"
            );
        }
    }
}

/// Ownership transferred from a shared library writer to final placement checks.
pub struct SharedLibraryOutput {
    pub image: crate::FinalImage,
    pub bytes: ImageBytes,
    pub final_text_bytes: ImageBytes,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutableImageOutput {
    pub bytes: ImageBytes,
    pub final_image_layout: crate::FinalImageLayout,
    pub final_text_bytes: ImageBytes,
    pub final_data_bytes: ImageBytes,
    pub final_import_data_bytes: Vec<u8>,
    pub file_name: Arc<str>,
    pub format: Arc<str>,
    pub text_bytes: usize,
    pub data_bytes: usize,
    pub bss_bytes: usize,
    pub symbols: usize,
    pub imports: usize,
    pub relocations: usize,
    pub executable_regions: crate::PlacedExecutableRegionInventory,
    pub data_regions: crate::PlacedDataRegionInventory,
    pub import_data_regions: crate::PlacedDataRegionInventory,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedImageOutput {
    pub bytes: ImageBytes,
    pub final_image_layout: crate::FinalImageLayout,
    pub final_text_bytes: ImageBytes,
    pub final_data_bytes: ImageBytes,
    pub final_import_data_bytes: Vec<u8>,
    pub callback_placement_identity_report_fingerprint: u64, // Compact reporting fingerprint only (0 for direct executables).
    pub file_name: Arc<str>,
    pub format: Arc<str>,
    pub text_bytes: usize,
    pub data_bytes: usize,
    pub bss_bytes: usize,
    pub symbols: usize,
    pub relocations: usize,
    pub final_image_symbols: usize,
    pub final_image_imports: usize,
    pub final_image_relocations: usize,
    pub executable_regions: crate::PlacedExecutableRegionInventory,
    pub data_regions: crate::PlacedDataRegionInventory,
    pub import_data_regions: crate::PlacedDataRegionInventory,
}

impl EmittedImageOutput {
    pub fn validate_final_initialized_data_relocation_envelope(
        &self,
        encoded_data_bytes: &[u8],
        relocations: &native_object::RelocationPlan,
    ) -> Result<(), diagnostics::Diagnostic> {
        crate::relocation_envelope::validate_final_initialized_data_relocation_envelope(
            encoded_data_bytes,
            &self.final_data_bytes,
            relocations,
        )
    }
}

pub fn emitted_direct_executable_output(output: ExecutableImageOutput) -> EmittedImageOutput {
    EmittedImageOutput {
        bytes: output.bytes,
        final_image_layout: output.final_image_layout,
        final_text_bytes: output.final_text_bytes,
        final_data_bytes: output.final_data_bytes,
        final_import_data_bytes: output.final_import_data_bytes,
        callback_placement_identity_report_fingerprint: 0,
        file_name: output.file_name,
        format: output.format,
        text_bytes: output.text_bytes,
        data_bytes: output.data_bytes,
        bss_bytes: output.bss_bytes,
        symbols: output.symbols,
        relocations: output.relocations,
        final_image_symbols: output.symbols,
        final_image_imports: output.imports,
        final_image_relocations: output.relocations,
        executable_regions: output.executable_regions,
        data_regions: output.data_regions,
        import_data_regions: output.import_data_regions,
    }
}
