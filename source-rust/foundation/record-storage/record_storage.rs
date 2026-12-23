//! We store compiler graphs between invocations so we can recover them with
//! their sharing intact. In a self-contained record, the first visit to an
//! `Arc` assigns the next one-based number and writes a definition with its
//! payload. Later occurrences carry the same number and a reference tag. The
//! writer uses the allocation's address (paired with its `TypeId` and length
//! for slices) for the local lookup. The reader reserves the numbered slot
//! before decoding the payload and fills it once the value is complete. A
//! reference must find a filled slot of the expected type, which rules out
//! forward references and cycles.
//!
//! Both writer and reader bound encoded byte length, element counts, and
//! nesting depth. Before reserving a sequence's storage, the reader charges its
//! element count times its element size against the allocation budget. Owners
//! of process-local generations can register their domain and pair each stored
//! generation with a fresh number and its payload. Later references in that
//! domain must use a generation the reader has already restored; without a
//! remapping domain, the reader preserves the stored number.
//!
//! The derive writes struct fields in declaration order and tags enum variants
//! with their zero-based position as a varint `u32`. Reordering fields or
//! variants changes the meaning of existing bytes, so this crate does not
//! attempt schema evolution: the source, checking, or realization owner matches
//! producer and input digests and applies current admission rules before
//! reusing any decoded candidate.
//!
//! The encoder lives in `writer.rs`, the decoder in `reader.rs`, standard-library
//! `Record` implementations in `values.rs`, the `#[derive(Record)]` proc-macro
//! in `derive/derive.rs`, and the unit tests in `tests.rs`.
//!
//! We can drop a graph after encoding it and recover two references to the same
//! allocation when we need it again:
//!
//! ```
//! use record_storage::{Record, RecordError, RecordLimits, decode, encode};
//! use std::sync::Arc;
//!
//! #[derive(Record)]
//! struct Graph {
//!     declaration: Arc<str>,
//!     reference: Arc<str>,
//! }
//!
//! # fn main() -> Result<(), RecordError> {
//! let name: Arc<str> = Arc::from("entry");
//! let graph = Graph {
//!     declaration: Arc::clone(&name),
//!     reference: name,
//! };
//! let limits = RecordLimits::default();
//! let bytes = encode(&graph, limits)?;
//! drop(graph);
//!
//! let restored: Graph = decode(&bytes, limits)?;
//! assert_eq!(restored.declaration.as_ref(), "entry");
//! assert!(Arc::ptr_eq(&restored.declaration, &restored.reference));
//! # Ok(())
//! # }
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

extern crate self as record_storage;

mod reader;
#[cfg(test)]
mod tests;
mod values;
mod writer;

pub use reader::{RecordReader, decode_beside, decode_with_budget};
pub use values::write_in_canonical_key_order;
pub use writer::{RecordWriter, Renumbering, encode_beside, encode_beside_with, encode_with};

pub use record_storage_derive::Record;

use std::borrow::Cow;
use std::fmt;

pub trait Record: Sized {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError>;
    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError>;

    #[doc(hidden)]
    #[inline]
    fn write_slice(slice: &[Self], output: &mut RecordWriter) -> Result<(), RecordError> {
        for value in slice {
            value.write(output)?;
        }
        Ok(())
    }

    #[doc(hidden)]
    #[inline]
    fn read_vec<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Vec<Self>, RecordError> {
        let initial_capacity = if std::mem::size_of::<Self>() == 0 {
            length
        } else {
            length.min(input.remaining_bytes())
        };
        let mut values = Vec::with_capacity(initial_capacity);
        for _ in 0..length {
            values.push(Self::read(input)?);
        }
        Ok(values)
    }

    #[doc(hidden)]
    #[inline]
    fn read_boxed_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<Box<[Self]>, RecordError> {
        Self::read_vec(length, input).map(Vec::into_boxed_slice)
    }

    #[doc(hidden)]
    #[inline]
    fn read_arc_slice<Context>(
        length: usize,
        input: &mut RecordReader<'_, Context>,
    ) -> Result<std::sync::Arc<[Self]>, RecordError>
    where
        Self: 'static,
    {
        Self::read_vec(length, input).map(std::sync::Arc::<[Self]>::from)
    }

    #[doc(hidden)]
    #[inline]
    fn read_array<Context, const N: usize>(
        input: &mut RecordReader<'_, Context>,
    ) -> Result<[Self; N], RecordError> {
        let values = Self::read_vec(N, input)?;
        values
            .try_into()
            .map_err(|_| input.error("fixed array construction failed"))
    }
}

/// Bytes in one Arc allocation, including its reference counts and alignment
/// padding before and after the value. None means the layout would overflow.
pub fn shared_allocation_bytes(value: std::alloc::Layout) -> Option<usize> {
    let (layout, _) = std::alloc::Layout::new::<[usize; 2]>().extend(value).ok()?;
    Some(layout.pad_to_align().size())
}

pub fn encode<T: Record>(value: &T, limits: RecordLimits) -> Result<Vec<u8>, RecordError> {
    let mut output = RecordWriter::new(limits);
    value.write(&mut output)?;
    Ok(output.finish())
}

pub fn decode<T: Record>(bytes: &[u8], mut limits: RecordLimits) -> Result<T, RecordError> {
    decode_with_budget(bytes, &mut limits)
}

#[derive(Clone, Copy)]
pub struct RecordLimits {
    pub bytes: usize,      // Max encoded record size in bytes.
    pub allocation: usize, // Max decoded heap bytes charged before allocating.
    pub elements: usize,   // Max total sequence elements, shared objects, and remapped generations.
    pub depth: usize,      // Max nested `record(...)` calls on both write and read.
}

impl Default for RecordLimits {
    fn default() -> Self {
        Self {
            bytes: 64 * 1024 * 1024,
            allocation: 512 * 1024 * 1024,
            elements: 4 * 1024 * 1024,
            depth: 128,
        }
    }
}

#[derive(Debug)]
pub struct RecordError {
    pub position: usize, // Byte offset in the encoded stream where encoding or decoding failed.
    pub reason: Cow<'static, str>,
}

impl fmt::Display for RecordError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "compiler record at byte {}: {}",
            self.position, self.reason
        )
    }
}

impl std::error::Error for RecordError {}

/// Borrow one enum payload while exhaustively naming its other variants.
#[macro_export]
macro_rules! enum_variant_accessor {
    ($method:ident, $variant:ident; $result:ty; $($rest:tt)*) => {
        pub const fn $method(&self) -> Option<&$result> {
            match self {
                Self::$variant(result) => Some(result),
                $($rest)* => None,
            }
        }
    };
}
