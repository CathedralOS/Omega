//! Pointer-free binary slabs that are read in place.
//!
//! A slab is one byte run whose first byte sits on a 64-byte boundary. Fields
//! are little-endian and naturally aligned, and cross-references are `u32` row
//! numbers or `u64` byte offsets. The same bytes therefore serve on disk and in
//! memory, and a mapped file needs no decoding step.
//!
//! [`FlatSlabWriter`] refuses a misaligned field when a format is written, and
//! [`AlignedSlabCursor`] refuses one when it is read, so padding is always an
//! explicit field that the format owner checks. This module checks placement
//! and bounds only. The format owner still checks digests, reserved bits, row
//! order and trust before it uses a row.

/// Boundary of a slab's first byte: one cache line.
pub const SLAB_ALIGNMENT: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlabError {
    /// The slab does not start on a [`SLAB_ALIGNMENT`] boundary.
    UnalignedBase {
        address: usize,
    },
    /// A field does not sit on a multiple of its own size.
    UnalignedField {
        offset: usize,
        alignment: usize,
    },
    /// A read or write runs past the end.
    OutOfBounds {
        offset: usize,
        bytes: usize,
    },
    /// The writer stopped before filling the declared length.
    Unfilled {
        written: usize,
        declared: usize,
    },
    WrongMagic,
    TooLarge,
}

impl std::fmt::Display for SlabError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnalignedBase { address } => write!(
                formatter,
                "slab address {address:#x} is not {SLAB_ALIGNMENT}-byte aligned"
            ),
            Self::UnalignedField { offset, alignment } => write!(
                formatter,
                "slab field at byte {offset} is not {alignment}-byte aligned"
            ),
            Self::OutOfBounds { offset, bytes } => {
                write!(formatter, "slab has no {bytes} bytes at byte {offset}")
            }
            Self::Unfilled { written, declared } => {
                write!(formatter, "slab holds {written} of {declared} bytes")
            }
            Self::WrongMagic => write!(formatter, "slab has another format's magic"),
            Self::TooLarge => write!(formatter, "slab length overflows memory"),
        }
    }
}

impl std::error::Error for SlabError {}

/// First 16 bytes of every slab format.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlabHeader {
    pub magic: [u8; 8],
    pub format_marker: u16,
    pub vocabulary_marker: u16,
    pub row_count: u32,
}

/// Owned slab bytes on a 64-byte boundary.
#[derive(Debug)]
pub struct FlatSlab {
    storage: Vec<u8>, // `SLAB_ALIGNMENT - 1` spare bytes leave room to align `start`.
    start: usize,
    len: usize,
}

impl FlatSlab {
    fn zeroed(element_count: usize) -> Result<Self, SlabError> {
        let capacity = element_count
            .checked_add(SLAB_ALIGNMENT - 1)
            .ok_or(SlabError::TooLarge)?;
        let storage = vec![0; capacity];
        let address = storage.as_ptr() as usize;
        let start = address.wrapping_neg() % SLAB_ALIGNMENT;
        Ok(Self {
            storage,
            start,
            len: element_count,
        })
    }

    /// Copies `bytes` to an aligned allocation.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SlabError> {
        let mut slab = Self::zeroed(bytes.len())?;
        slab.as_bytes_mut().copy_from_slice(bytes);
        Ok(slab)
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.storage[self.start..self.start + self.len]
    }

    #[inline]
    fn as_bytes_mut(&mut self) -> &mut [u8] {
        &mut self.storage[self.start..self.start + self.len]
    }
}

// A derived clone would keep `start` while the copied allocation moves.
impl Clone for FlatSlab {
    fn clone(&self) -> Self {
        Self::from_bytes(self.as_bytes()).expect("an existing slab length fits memory")
    }
}

impl PartialEq for FlatSlab {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Eq for FlatSlab {}

/// Fills a slab of a known length from front to back.
#[derive(Debug)]
pub struct FlatSlabWriter {
    slab: FlatSlab,
    written: usize,
}

impl FlatSlabWriter {
    pub fn new(byte_length: usize) -> Result<Self, SlabError> {
        Ok(Self {
            slab: FlatSlab::zeroed(byte_length)?,
            written: 0,
        })
    }

    pub fn header(&mut self, header: SlabHeader) -> Result<(), SlabError> {
        self.bytes(&header.magic)?;
        self.bytes(&header.format_marker.to_le_bytes())?;
        self.bytes(&header.vocabulary_marker.to_le_bytes())?;
        self.u32(header.row_count)
    }

    pub fn u32(&mut self, value: u32) -> Result<(), SlabError> {
        check_field(self.written, 4)?;
        self.bytes(&value.to_le_bytes())
    }

    pub fn u64(&mut self, value: u64) -> Result<(), SlabError> {
        check_field(self.written, 8)?;
        self.bytes(&value.to_le_bytes())
    }

    /// Appends bytes that need no alignment, such as digests and packed rows.
    pub fn bytes(&mut self, bytes: &[u8]) -> Result<(), SlabError> {
        let offset = self.written;
        let end = checked_end(offset, bytes.len(), self.slab.len)?;
        self.slab.as_bytes_mut()[offset..end].copy_from_slice(bytes);
        self.written = end;
        Ok(())
    }

    /// Replaces bytes already written, for a digest over rows that follow it.
    pub fn overwrite(&mut self, offset: usize, bytes: &[u8]) -> Result<(), SlabError> {
        let end = checked_end(offset, bytes.len(), self.written)?;
        self.slab.as_bytes_mut()[offset..end].copy_from_slice(bytes);
        Ok(())
    }

    /// Bytes written so far.
    pub fn written(&self) -> &[u8] {
        &self.slab.as_bytes()[..self.written]
    }

    pub fn finish(self) -> Result<FlatSlab, SlabError> {
        if self.written != self.slab.len {
            return Err(SlabError::Unfilled {
                written: self.written,
                declared: self.slab.len,
            });
        }
        Ok(self.slab)
    }
}

/// Reads a borrowed slab from front to back without copying it.
#[derive(Debug, Clone, Copy)]
pub struct AlignedSlabCursor<'slab> {
    bytes: &'slab [u8],
    offset: usize,
}

impl<'slab> AlignedSlabCursor<'slab> {
    pub fn open(bytes: &'slab [u8]) -> Result<Self, SlabError> {
        let address = bytes.as_ptr() as usize;
        if !address.is_multiple_of(SLAB_ALIGNMENT) {
            return Err(SlabError::UnalignedBase { address });
        }
        Ok(Self { bytes, offset: 0 })
    }

    /// Reads the common header and refuses another format's magic. The caller
    /// checks the markers, whose supported values belong to its format.
    pub fn header(&mut self, magic: &[u8; 8]) -> Result<SlabHeader, SlabError> {
        let found = self.array()?;
        if found != *magic {
            return Err(SlabError::WrongMagic);
        }
        Ok(SlabHeader {
            magic: found,
            format_marker: u16::from_le_bytes(self.array()?),
            vocabulary_marker: u16::from_le_bytes(self.array()?),
            row_count: self.u32()?,
        })
    }

    pub fn u32(&mut self) -> Result<u32, SlabError> {
        check_field(self.offset, 4)?;
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub fn u64(&mut self) -> Result<u64, SlabError> {
        check_field(self.offset, 8)?;
        Ok(u64::from_le_bytes(self.array()?))
    }

    pub fn array<const BYTES: usize>(&mut self) -> Result<[u8; BYTES], SlabError> {
        let mut array = [0; BYTES];
        array.copy_from_slice(self.take(BYTES)?);
        Ok(array)
    }

    /// Borrows the next `bytes` bytes in place.
    pub fn take(&mut self, bytes: usize) -> Result<&'slab [u8], SlabError> {
        let end = checked_end(self.offset, bytes, self.bytes.len())?;
        let taken = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(taken)
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.bytes.len() - self.offset
    }
}

#[inline]
fn check_field(offset: usize, alignment: usize) -> Result<(), SlabError> {
    if offset.is_multiple_of(alignment) {
        Ok(())
    } else {
        Err(SlabError::UnalignedField { offset, alignment })
    }
}

#[inline]
fn checked_end(offset: usize, bytes: usize, limit: usize) -> Result<usize, SlabError> {
    offset
        .checked_add(bytes)
        .filter(|&end| end <= limit)
        .ok_or(SlabError::OutOfBounds { offset, bytes })
}

#[cfg(test)]
mod tests {
    use super::{
        AlignedSlabCursor, FlatSlab, FlatSlabWriter, SLAB_ALIGNMENT, SlabError, SlabHeader,
    };

    const HEADER: SlabHeader = SlabHeader {
        magic: *b"PSITEST\0",
        format_marker: 3,
        vocabulary_marker: 143,
        row_count: 2,
    };

    fn sample() -> FlatSlab {
        let mut writer = FlatSlabWriter::new(32).unwrap();
        writer.header(HEADER).unwrap();
        writer.u64(u64::MAX - 1).unwrap();
        writer.u32(7).unwrap();
        writer.bytes(&[0; 4]).unwrap();
        writer.overwrite(28, &[1, 2, 3, 4]).unwrap();
        writer.finish().unwrap()
    }

    #[test]
    fn bytes_round_trip_with_a_fixed_layout() {
        let slab = sample();
        let mut expected = b"PSITEST\0\x03\0\x8f\0\x02\0\0\0".to_vec();
        expected.extend((u64::MAX - 1).to_le_bytes());
        expected.extend([7, 0, 0, 0, 1, 2, 3, 4]);
        assert_eq!(slab.as_bytes(), expected);

        let mut cursor = AlignedSlabCursor::open(slab.as_bytes()).unwrap();
        assert_eq!(cursor.header(b"PSITEST\0"), Ok(HEADER));
        assert_eq!(cursor.u64(), Ok(u64::MAX - 1));
        assert_eq!(cursor.u32(), Ok(7));
        let tail = cursor.take(4).unwrap();
        assert!(std::ptr::eq(tail, &slab.as_bytes()[28..])); // Borrowed, not copied.
        assert_eq!(cursor.remaining(), 0);
        assert_eq!(
            cursor.u32(),
            Err(SlabError::OutOfBounds {
                offset: 32,
                bytes: 4
            })
        );
    }

    #[test]
    fn every_owned_slab_and_clone_is_aligned() {
        for element_count in 0..200 {
            let slab = FlatSlab::from_bytes(&vec![5; element_count]).unwrap();
            let copy = slab.clone();
            for bytes in [slab.as_bytes(), copy.as_bytes()] {
                assert_eq!(bytes.len(), element_count);
                assert!((bytes.as_ptr() as usize).is_multiple_of(SLAB_ALIGNMENT));
            }
            assert_eq!(slab, copy);
        }
        assert_ne!(sample(), FlatSlab::from_bytes(&[0; 32]).unwrap());
    }

    #[test]
    fn misplaced_reads_are_refused() {
        let slab = sample();
        assert!(matches!(
            AlignedSlabCursor::open(&slab.as_bytes()[8..]),
            Err(SlabError::UnalignedBase { .. })
        ));
        let mut cursor = AlignedSlabCursor::open(slab.as_bytes()).unwrap();
        assert_eq!(cursor.header(b"PSIALN\0\0"), Err(SlabError::WrongMagic));
        let mut cursor = AlignedSlabCursor::open(slab.as_bytes()).unwrap();
        cursor.take(4).unwrap();
        assert_eq!(
            cursor.u64(),
            Err(SlabError::UnalignedField {
                offset: 4,
                alignment: 8
            })
        );
        assert_eq!(
            cursor.take(usize::MAX),
            Err(SlabError::OutOfBounds {
                offset: 4,
                bytes: usize::MAX
            })
        );
        let mut short = AlignedSlabCursor::open(&slab.as_bytes()[..15]).unwrap();
        assert!(matches!(
            short.header(b"PSITEST\0"),
            Err(SlabError::OutOfBounds { .. })
        ));
    }

    #[test]
    fn misplaced_or_incomplete_writes_are_refused() {
        let mut writer = FlatSlabWriter::new(8).unwrap();
        writer.bytes(&[1; 2]).unwrap();
        assert_eq!(
            writer.u32(1),
            Err(SlabError::UnalignedField {
                offset: 2,
                alignment: 4
            })
        );
        assert_eq!(
            writer.bytes(&[0; 7]),
            Err(SlabError::OutOfBounds {
                offset: 2,
                bytes: 7
            })
        );
        assert_eq!(
            writer.overwrite(1, &[0; 2]),
            Err(SlabError::OutOfBounds {
                offset: 1,
                bytes: 2
            })
        );
        assert_eq!(writer.written(), [1, 1]);
        assert_eq!(
            writer.finish(),
            Err(SlabError::Unfilled {
                written: 2,
                declared: 8
            })
        );
        assert_eq!(
            FlatSlabWriter::new(usize::MAX).err(),
            Some(SlabError::TooLarge)
        );
    }
}
