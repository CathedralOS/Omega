//! We keep source locations as byte offsets (`Span` and `SourceSpan`) so the
//! parser can point into its original input and recover exact spellings without
//! copying. When we render a location for diagnostics, `SourcePosition::of`
//! scans the UTF-8 prefix before the byte offset: lines and columns are
//! one-based, `\n` starts a new line, and every other Unicode scalar advances
//! the column by one.
//!
//! A `SourceBytes` view keeps the original `Arc<Vec<u8>>` allocation alive so
//! slicing a range needs no copy, while equality and hashing operate strictly
//! on the sliced bytes. All empty views share one empty buffer, so an empty
//! literal cannot keep the token stream's packed bytes alive.
//!
//! ```
//! use source_text::{SourceBytes, SourcePosition};
//! use std::sync::Arc;
//!
//! let text = "é\nx";
//! let bytes = Arc::new(text.as_bytes().to_vec());
//! let spelling = SourceBytes::from_shared(Arc::clone(&bytes), 0..2);
//! drop(bytes);
//! assert_eq!(spelling.as_ref(), "é".as_bytes());
//! assert_eq!(SourcePosition::of(text, 2).column, 2);
//! assert_eq!(SourcePosition::of(text, 3).line, 2);
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use std::fmt;
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, record_storage::Record)]
pub struct Span {
    pub start: usize, // Inclusive byte offset into the source buffer.
    pub end: usize,   // Exclusive byte offset; `end <= start` represents an empty span.
}

impl Span {
    #[inline]
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    #[inline]
    pub const fn len(self) -> usize {
        self.end.saturating_sub(self.start)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.end <= self.start
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub struct SourceId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, record_storage::Record)]
pub struct SourceSpan {
    pub source_id: SourceId,
    pub span: Span,
}

impl SourceSpan {
    #[inline]
    pub const fn new(source_id: SourceId, span: Span) -> Self {
        Self { source_id, span }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourcePosition {
    pub line: usize,   // 1-based line number.
    pub column: usize, // 1-based Unicode scalar column on `line`.
}

impl SourcePosition {
    pub fn of(source: &str, byte_offset: usize) -> Self {
        LineCursor::new(source).advance_to(byte_offset)
    }
}

/// One-based Unicode scalar positions for a single UTF-8 source.
/// Sorted queries cost O(bytes traversed + queries), including offsets inside a scalar.
#[derive(Debug, Clone, Copy)]
pub struct LineCursor<'source> {
    source: &'source str,
    offset: usize,
    position: SourcePosition,
}

impl<'source> LineCursor<'source> {
    pub const fn new(source: &'source str) -> Self {
        Self {
            source,
            offset: 0,
            position: SourcePosition { line: 1, column: 1 },
        }
    }

    pub const fn source(&self) -> &'source str {
        self.source
    }

    pub fn advance_to(&mut self, byte_offset: usize) -> SourcePosition {
        let target = byte_offset.min(self.source.len());
        if target < self.offset {
            *self = Self::new(self.source);
        }
        if target == self.offset {
            return self.position;
        }
        // Count a scalar when its leading byte enters the prefix. A query can
        // split a scalar, so slicing the str itself would be incorrect.
        for &byte in &self.source.as_bytes()[self.offset..target] {
            if byte == b'\n' {
                self.position.line += 1;
                self.position.column = 1;
            } else if byte & 0xc0 != 0x80 {
                self.position.column += 1;
            }
        }
        self.offset = target;
        self.position
    }
}

#[derive(Clone)]
pub struct SourceBytes {
    storage: Arc<Vec<u8>>, // Backing buffer kept alive across views; empty views share one static Arc.
    start: usize,          // Inclusive byte offset within `storage`; always `<= end`.
    end: usize,            // Exclusive byte offset within `storage`; always `<= storage.len()`.
}

impl record_storage::Record for SourceBytes {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.storage.write(output)?;
            self.start.write(output)?;
            self.end.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let storage = Arc::<Vec<u8>>::read(input)?;
            let start = usize::read(input)?;
            let end = usize::read(input)?;
            Self::checked_view(storage, start..end).map_err(|reason| input.error(reason))
        })
    }
}

impl SourceBytes {
    fn empty_storage() -> Arc<Vec<u8>> {
        static EMPTY: OnceLock<Arc<Vec<u8>>> = OnceLock::new();
        Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
    }

    pub fn from_shared(storage: Arc<Vec<u8>>, range: std::ops::Range<usize>) -> Self {
        Self::checked_view(storage, range).expect("invalid shared source byte range")
    }

    fn checked_view(
        storage: Arc<Vec<u8>>,
        range: std::ops::Range<usize>,
    ) -> Result<Self, &'static str> {
        if range.start > range.end || range.end > storage.len() {
            return Err("source byte range exceeds backing storage");
        }
        if range.start == range.end {
            return Ok(Self::default());
        }
        Ok(Self {
            storage,
            start: range.start,
            end: range.end,
        })
    }
}

impl Default for SourceBytes {
    fn default() -> Self {
        Self {
            storage: Self::empty_storage(),
            start: 0,
            end: 0,
        }
    }
}

impl From<Vec<u8>> for SourceBytes {
    fn from(bytes: Vec<u8>) -> Self {
        if bytes.is_empty() {
            return Self::default();
        }
        let end = bytes.len();
        Self {
            storage: Arc::new(bytes),
            start: 0,
            end,
        }
    }
}

impl From<&[u8]> for SourceBytes {
    fn from(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Self::default();
        }
        Self::from(bytes.to_vec())
    }
}

impl<const LENGTH: usize> From<&[u8; LENGTH]> for SourceBytes {
    fn from(bytes: &[u8; LENGTH]) -> Self {
        Self::from(bytes.as_slice())
    }
}

impl Deref for SourceBytes {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        &self.storage[self.start..self.end]
    }
}

impl AsRef<[u8]> for SourceBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl fmt::Debug for SourceBytes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_ref(), formatter)
    }
}

impl PartialEq for SourceBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        // Short-circuit identical slices of the same backing buffer before comparing bytes.
        (Arc::ptr_eq(&self.storage, &other.storage)
            && self.start == other.start
            && self.end == other.end)
            || self.as_ref() == other.as_ref()
    }
}

impl Eq for SourceBytes {}

impl std::hash::Hash for SourceBytes {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_ref().hash(state);
    }
}

enum LiteralEscape {
    Plain,
    Short(&'static str),
    Hex,
}

fn literal_escape(byte: u8) -> LiteralEscape {
    match byte {
        b'\\' => LiteralEscape::Short("\\\\"),
        b'"' => LiteralEscape::Short("\\\""),
        b'\n' => LiteralEscape::Short("\\n"),
        b'\r' => LiteralEscape::Short("\\r"),
        b'\t' => LiteralEscape::Short("\\t"),
        b' '..=b'~' => LiteralEscape::Plain,
        _ => LiteralEscape::Hex,
    }
}

fn plain_text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).expect("plain ASCII run is valid UTF-8")
}

/// Write the body of a byte literal directly into a diagnostic or string.
/// Consecutive printable bytes share a single write.
pub fn write_escaped_bytes(output: &mut impl fmt::Write, bytes: &[u8]) -> fmt::Result {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut plain_start = 0;
    for (position, &byte) in bytes.iter().enumerate() {
        let hex_escape;
        let escape = match literal_escape(byte) {
            LiteralEscape::Plain => continue,
            LiteralEscape::Short(text) => text,
            LiteralEscape::Hex => {
                hex_escape = [
                    b'\\',
                    b'x',
                    HEX[usize::from(byte >> 4)],
                    HEX[usize::from(byte & 15)],
                ];
                plain_text(&hex_escape)
            }
        };
        if plain_start < position {
            output.write_str(plain_text(&bytes[plain_start..position]))?;
        }
        output.write_str(escape)?;
        plain_start = position + 1;
    }
    if plain_start < bytes.len() {
        output.write_str(plain_text(&bytes[plain_start..]))?;
    }
    Ok(())
}

pub fn display_literal_bytes(bytes: &[u8]) -> String {
    // Copy the first plain run directly. Only an escaped suffix needs
    // a sizing pass before reserving the complete quoted output.
    let plain_length = bytes
        .iter()
        .position(|&byte| !matches!(literal_escape(byte), LiteralEscape::Plain))
        .unwrap_or(bytes.len());
    let (prefix, suffix) = bytes.split_at(plain_length);
    let length = suffix.iter().fold(plain_length + 2, |length, &byte| {
        let width = match literal_escape(byte) {
            LiteralEscape::Plain => 1,
            LiteralEscape::Short(text) => text.len(),
            LiteralEscape::Hex => 4,
        };
        length.saturating_add(width)
    });
    let mut output = String::with_capacity(length);
    output.push('"');
    output.push_str(plain_text(prefix));
    write_escaped_bytes(&mut output, suffix).expect("writing into a String cannot fail");
    output.push('"');
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn byte_view_equality_uses_contents_independent_of_owner_and_offset() {
        let storage = Arc::new(vec![9, 0, 255, 8]);
        let view = SourceBytes::from_shared(storage.clone(), 1..3);
        let view_clone = view.clone();
        let separate = SourceBytes::from(vec![0, 255]);
        assert_eq!(view, view_clone);
        assert_eq!(view, separate);
        assert_ne!(view, SourceBytes::from_shared(storage, 0..2));
        assert_eq!(format!("{view:?}"), "[0, 255]");
        assert_eq!(Span::new(7, 12).len(), 5);
        assert!(!Span::new(7, 12).is_empty());
        assert_eq!(Span::new(12, 7).len(), 0);
        assert!(Span::new(12, 7).is_empty());
    }

    #[test]
    fn empty_source_bytes_shares_static_storage_without_per_value_allocations() {
        let from_default = SourceBytes::default();
        let from_empty_slice = SourceBytes::from(&[][..]);
        let from_empty_vec = SourceBytes::from(Vec::new());
        assert!(from_default.is_empty());
        assert_eq!(from_default, from_empty_slice);
        assert_eq!(from_default, from_empty_vec);
        assert!(Arc::ptr_eq(
            &from_default.storage,
            &from_empty_slice.storage
        ));
        assert!(Arc::ptr_eq(&from_default.storage, &from_empty_vec.storage));
    }

    #[test]
    fn empty_views_leave_the_packed_literal_buffer_reusable() {
        let mut storage = Arc::new(b"other literals".to_vec());
        let empty = SourceBytes::default();
        for offset in [0, 5, storage.len()] {
            let view = SourceBytes::from_shared(Arc::clone(&storage), offset..offset);
            assert!(Arc::get_mut(&mut storage).is_some());
            assert!(Arc::ptr_eq(&view.storage, &empty.storage));
            assert_eq!((view.start, view.end), (0, 0));
            assert!(view.is_empty());
        }
    }

    #[test]
    fn source_position_matches_char_indices_for_utf8_and_mid_scalar_offsets() {
        let samples = ["", "abc", "é\nx", "a\r\n€😀z\n\nend", "😀\r\ne\u{301}\n"];
        for sample in samples {
            let mut cursor = LineCursor::new(sample);
            for offset in
                (0..=(sample.len() + 2)).chain([usize::MAX, 2, 2, 5, 1, 1, 0, 0, sample.len()])
            {
                let mut expected_line = 1;
                let mut expected_column = 1;
                for (char_byte_index, scalar) in sample.char_indices() {
                    if char_byte_index >= offset {
                        break;
                    }
                    if scalar == '\n' {
                        expected_line += 1;
                        expected_column = 1;
                    } else {
                        expected_column += 1;
                    }
                }
                let expected = SourcePosition {
                    line: expected_line,
                    column: expected_column,
                };
                assert_eq!(
                    cursor.advance_to(offset),
                    expected,
                    "cursor at {offset} in {sample:?}"
                );
                assert_eq!(
                    SourcePosition::of(sample, offset),
                    expected,
                    "lookup at {offset} in {sample:?}"
                );
            }
        }
    }

    #[test]
    fn quoted_and_streamed_literals_cover_every_byte() {
        use std::fmt::Write;
        let bytes: [u8; 256] = std::array::from_fn(|index| index as u8);
        let mut expected = String::new();
        for byte in bytes {
            match byte {
                b'\\' => expected.push_str("\\\\"),
                b'"' => expected.push_str("\\\""),
                b'\n' => expected.push_str("\\n"),
                b'\r' => expected.push_str("\\r"),
                b'\t' => expected.push_str("\\t"),
                b' '..=b'~' => expected.push(char::from(byte)),
                _ => write!(expected, "\\x{byte:02x}").unwrap(),
            }
        }
        assert_eq!(display_literal_bytes(&bytes), format!("\"{expected}\""));
        let mut message = String::from("prefix ");
        write_escaped_bytes(&mut message, &bytes).unwrap();
        assert_eq!(message, format!("prefix {expected}"));
        assert_eq!(display_literal_bytes(b"plain\nend"), "\"plain\\nend\"");
    }

    #[test]
    fn display_literal_bytes_escapes_control_quotes_and_non_ascii() {
        assert_eq!(display_literal_bytes(b""), "\"\"");
        assert_eq!(display_literal_bytes(b"hello ~!"), "\"hello ~!\"");
        assert_eq!(
            display_literal_bytes(&[b'\\', b'"', b'\n', b'\r', b'\t', 0x00, 0x1f, 0x7f, 0xff]),
            "\"\\\\\\\"\\n\\r\\t\\x00\\x1f\\x7f\\xff\""
        );
    }

    #[test]
    fn source_bytes_record_roundtrip_and_rejects_out_of_bounds_ranges() {
        let limits = record_storage::RecordLimits::default();
        let storage = Arc::new(b"hello world".to_vec());
        let first = SourceBytes::from_shared(Arc::clone(&storage), 0..5);
        let second = SourceBytes::from_shared(storage, 6..11);
        let encoded = record_storage::encode(&(first.clone(), second.clone()), limits).unwrap();
        let (decoded_first, decoded_second): (SourceBytes, SourceBytes) =
            record_storage::decode(&encoded, limits).unwrap();
        assert_eq!(decoded_first.as_ref(), b"hello");
        assert_eq!(decoded_second.as_ref(), b"world");
        assert!(Arc::ptr_eq(&decoded_first.storage, &decoded_second.storage));

        // Older records can locate an empty view inside a packed buffer.
        let raw = (Arc::new(b"abcde".to_vec()), 3usize, 3usize);
        let encoded = record_storage::encode(&raw, limits).unwrap();
        let empty: SourceBytes = record_storage::decode(&encoded, limits).unwrap();
        assert_eq!((empty.start, empty.end), (0, 0));
        assert!(Arc::ptr_eq(&empty.storage, &SourceBytes::default().storage));

        // Corrupt records with inverted or out-of-bounds ranges must fail closed instead of
        // constructing a `SourceBytes` whose `Deref` panics.
        for (start, end) in [(4usize, 2usize), (0, 6), (6, 6), (usize::MAX, usize::MAX)] {
            let raw = (Arc::new(b"abcde".to_vec()), start, end);
            let corrupt_bytes = record_storage::encode(&raw, limits).unwrap();
            let err = record_storage::decode::<SourceBytes>(&corrupt_bytes, limits).unwrap_err();
            assert!(
                err.reason.contains("source byte range"),
                "unexpected error for range {start}..{end}: {err}"
            );
        }
    }
}
