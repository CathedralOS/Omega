/*!
We keep source locations as byte offsets so the parser can point into its
original input and recover the exact spelling. When we render a location,
`SourcePosition::of` scans the UTF-8 characters whose starting byte is before
the offset. Lines and columns start at one. A newline starts a new line and
each other Unicode scalar advances the column by one.
*/

/*!

A `SourceBytes` view keeps the original allocation alive with an `Arc`, so
taking a range needs no copy. Equality and hashing use the bytes in the range.
The test below compares a shared view with the same bytes in a separate
allocation.

```
use source_text::{SourceBytes, SourcePosition};
use std::sync::Arc;

let text = "é\nx";
let bytes = Arc::new(text.as_bytes().to_vec());
let spelling = SourceBytes::from_shared(Arc::clone(&bytes), 0..2);
drop(bytes);
assert_eq!(spelling.as_ref(), "é".as_bytes());
assert_eq!(SourcePosition::of(text, 2).column, 2);
assert_eq!(SourcePosition::of(text, 3).line, 2);
```
*/

#![forbid(unsafe_code)]

use std::fmt;
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, record_storage::Record)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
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
    pub fn new(source_id: SourceId, span: Span) -> Self {
        Self { source_id, span }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourcePosition {
    pub line: usize,
    pub column: usize,
}

impl SourcePosition {
    pub fn of(source: &str, byte_offset: usize) -> Self {
        if byte_offset == 0 {
            return SourcePosition { line: 1, column: 1 };
        }
        let bytes = source.as_bytes();
        let clamped_byte_offset = byte_offset.min(bytes.len());
        let source_prefix = &bytes[..clamped_byte_offset];

        let mut preceding_newline_count = 0usize;
        let mut line_start_byte_offset = 0usize;
        for (byte_index, &byte) in source_prefix.iter().enumerate() {
            if byte == b'\n' {
                preceding_newline_count += 1;
                line_start_byte_offset = byte_index + 1;
            }
        }

        // In valid UTF-8, every scalar starts at a non-continuation byte
        // (`(b & 0xC0) != 0x80`), and `\n` never appears inside a multibyte scalar.
        let preceding_scalar_count = source_prefix[line_start_byte_offset..]
            .iter()
            .filter(|&&byte| (byte & 0xC0) != 0x80)
            .count();

        SourcePosition {
            line: preceding_newline_count + 1,
            column: preceding_scalar_count + 1,
        }
    }
}

#[derive(Clone, record_storage::Record)]
pub struct SourceBytes {
    storage: Arc<Vec<u8>>,
    start: usize,
    end: usize,
}

impl SourceBytes {
    fn empty_storage() -> Arc<Vec<u8>> {
        static EMPTY: OnceLock<Arc<Vec<u8>>> = OnceLock::new();
        Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
    }

    pub fn from_shared(storage: Arc<Vec<u8>>, range: std::ops::Range<usize>) -> Self {
        assert!(range.start <= range.end && range.end <= storage.len());
        Self {
            storage,
            start: range.start,
            end: range.end,
        }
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
    fn eq(&self, other: &Self) -> bool {
        self.as_ref() == other.as_ref()
    }
}

impl Eq for SourceBytes {}

impl std::hash::Hash for SourceBytes {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_ref().hash(state);
    }
}

pub fn display_literal_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut escaped_bytes = Vec::with_capacity(bytes.len().saturating_add(2));
    escaped_bytes.push(b'"');
    let mut plain_run_start_offset = 0usize;
    for (byte_index, &byte) in bytes.iter().enumerate() {
        let is_unescaped_ascii = (0x20..=0x7e).contains(&byte) && byte != b'\\' && byte != b'"';
        if is_unescaped_ascii {
            continue;
        }
        if plain_run_start_offset < byte_index {
            escaped_bytes.extend_from_slice(&bytes[plain_run_start_offset..byte_index]);
        }
        match byte {
            b'\\' => escaped_bytes.extend_from_slice(b"\\\\"),
            b'"' => escaped_bytes.extend_from_slice(b"\\\""),
            b'\n' => escaped_bytes.extend_from_slice(b"\\n"),
            b'\r' => escaped_bytes.extend_from_slice(b"\\r"),
            b'\t' => escaped_bytes.extend_from_slice(b"\\t"),
            _ => escaped_bytes.extend_from_slice(&[
                b'\\',
                b'x',
                HEX[(byte >> 4) as usize],
                HEX[(byte & 0x0f) as usize],
            ]),
        }
        plain_run_start_offset = byte_index + 1;
    }
    if plain_run_start_offset < bytes.len() {
        escaped_bytes.extend_from_slice(&bytes[plain_run_start_offset..]);
    }
    escaped_bytes.push(b'"');
    String::from_utf8(escaped_bytes).expect("escaped literal bytes are valid ASCII")
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn byte_view_equality_uses_contents_independent_of_owner_and_offset() {
        let storage = Arc::new(vec![9, 0, 255, 8]);
        let view = SourceBytes::from_shared(storage.clone(), 1..3);
        let separate = SourceBytes::from(vec![0, 255]);
        assert_eq!(view, separate);
        assert_ne!(view, SourceBytes::from_shared(storage, 0..2));
        assert_eq!(format!("{view:?}"), "[0, 255]");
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
    fn source_position_matches_char_indices_for_utf8_and_mid_scalar_offsets() {
        let samples = ["", "abc", "é\nx", "a\n€😀z\n\nend"];
        for sample in samples {
            for offset in 0..=(sample.len() + 2) {
                let mut expected_line = 1;
                let mut expected_col = 1;
                for (char_byte_index, scalar) in sample.char_indices() {
                    if char_byte_index >= offset {
                        break;
                    }
                    if scalar == '\n' {
                        expected_line += 1;
                        expected_col = 1;
                    } else {
                        expected_col += 1;
                    }
                }
                assert_eq!(
                    SourcePosition::of(sample, offset),
                    SourcePosition {
                        line: expected_line,
                        column: expected_col,
                    },
                    "mismatch for sample={sample:?} offset={offset}"
                );
            }
        }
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
}
