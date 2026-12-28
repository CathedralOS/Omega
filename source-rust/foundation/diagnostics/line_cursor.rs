// Incremental O(N) byte-offset to one-based `(line, column)` cursor for batch
// diagnostic resolution and line-map tables.

/// Resolve diagnostic spans in source order, keeping Unicode scalar columns
/// distinct from the byte columns used by native line maps.
pub struct DiagnosticLineCursor<'source> {
    current: source_text::LineCursor<'source>,
}

impl Default for DiagnosticLineCursor<'_> {
    fn default() -> Self {
        Self {
            current: source_text::LineCursor::new(""),
        }
    }
}

impl<'source> DiagnosticLineCursor<'source> {
    pub fn resolve(
        &mut self,
        source: &'source str,
        span: source_text::Span,
    ) -> source_text::SourcePosition {
        // Compare allocation and length in constant time, even for equal text.
        if !std::ptr::eq(self.current.source(), source) {
            self.current = source_text::LineCursor::new(source);
        }
        self.current.advance_to(span.start)
    }
}

/// One-based `(line, column)` coordinate inside a source text buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineColumn {
    pub line: u32,   // One-based line number.
    pub column: u32, // One-based byte column within the line.
}

/// Incremental cursor that resolves byte offsets to one-based [`LineColumn`]
/// coordinates in O(N) total time across ascending offsets.
#[derive(Debug, Clone, Copy)]
pub struct LineCursor<'source> {
    bytes: &'source [u8],
    byte_offset: usize, // Current byte position in `bytes` (always <= `bytes.len()`).
    line: u32,          // One-based line number at `byte_offset`.
    line_start_offset: usize, // Byte offset of the first byte of the current line.
}

impl<'source> LineCursor<'source> {
    #[inline]
    pub const fn new(source: &'source str) -> Self {
        Self::from_bytes(source.as_bytes())
    }

    #[inline]
    pub const fn from_bytes(bytes: &'source [u8]) -> Self {
        Self {
            bytes,
            byte_offset: 0,
            line: 1,
            line_start_offset: 0,
        }
    }

    #[inline]
    pub fn reset(&mut self) {
        *self = Self::from_bytes(self.bytes);
    }

    #[inline]
    pub const fn current_byte_offset(&self) -> usize {
        self.byte_offset
    }

    #[inline]
    pub const fn current_line(&self) -> u32 {
        self.line
    }

    #[inline]
    pub const fn current_line_start_offset(&self) -> usize {
        self.line_start_offset
    }

    /// Advance (or rewind, if `target_byte_offset < self.byte_offset`) to
    /// `target_byte_offset` and return its one-based [`LineColumn`].
    /// Offsets past the end of the source clamp to `self.bytes.len()`.
    #[inline]
    pub fn advance_to(&mut self, target_byte_offset: usize) -> LineColumn {
        let clamped_target = target_byte_offset.min(self.bytes.len());
        if clamped_target < self.byte_offset {
            self.reset();
        }
        let mut cursor = self.byte_offset;
        while cursor < clamped_target {
            if let Some(relative_newline) = self.bytes[cursor..clamped_target]
                .iter()
                .position(|&byte| byte == b'\n')
            {
                let newline_offset = cursor + relative_newline;
                self.line = self.line.saturating_add(1);
                self.line_start_offset = newline_offset + 1;
                cursor = self.line_start_offset;
            } else {
                cursor = clamped_target;
            }
        }
        self.byte_offset = clamped_target;
        let effective_end = self.collapse_crlf(clamped_target);
        let column = u32::try_from(effective_end - self.line_start_offset)
            .unwrap_or(u32::MAX - 1)
            .saturating_add(1);
        LineColumn {
            line: self.line,
            column,
        }
    }

    // Both bytes of a CRLF pair share the line-end column. A standalone
    // carriage return is part of the line, including at end of input.
    fn collapse_crlf(&self, offset: usize) -> usize {
        if offset > self.line_start_offset
            && self.bytes.get(offset) == Some(&b'\n')
            && self.bytes[offset - 1] == b'\r'
        {
            offset - 1
        } else {
            offset
        }
    }

    /// Return the current line without its LF or CRLF terminator.
    pub fn current_line_bytes(&self) -> &'source [u8] {
        // advance_to already scanned the prefix through byte_offset.
        let line_end = self.bytes[self.byte_offset..]
            .iter()
            .position(|&byte| byte == b'\n')
            .map_or(self.bytes.len(), |relative| {
                self.collapse_crlf(self.byte_offset + relative)
            });
        &self.bytes[self.line_start_offset..line_end]
    }

    /// Resolve a slice of byte offsets into `output` (appending one [`LineColumn`]
    /// per offset). When `offsets` is sorted ascending, the entire batch runs in
    /// O(source.len() + offsets.len()).
    pub fn resolve_batch(&mut self, offsets: &[usize], output: &mut Vec<LineColumn>) {
        output.reserve(offsets.len());
        for &offset in offsets {
            output.push(self.advance_to(offset));
        }
    }
}

/// Resolve a single byte offset in `source` to its one-based [`LineColumn`].
#[inline]
pub fn resolve_line_column(source: &str, byte_offset: usize) -> LineColumn {
    let mut cursor = LineCursor::new(source);
    cursor.advance_to(byte_offset)
}

#[cfg(test)]
mod tests {
    use super::{LineColumn, LineCursor, resolve_line_column};

    #[test]
    fn diagnostic_spans_switch_sources_and_rewind_without_losing_scalar_columns() {
        use source_text::{SourcePosition, Span};
        let mut cursor = super::DiagnosticLineCursor::default();
        let shared = "é\nabc";
        for (source, offset) in [
            ("", 0),
            (&shared[..2], 2),
            (&shared[3..], 2),
            (shared, 5),
            (&shared[..2], 5),
            ("é\nabc", 3),
            ("é\nabc", 5),
            ("abcdef", 5),
            ("abcdef", 2),
            ("é\r\n", 3),
        ] {
            assert_eq!(
                cursor.resolve(source, Span::new(offset, offset)),
                SourcePosition::of(source, offset)
            );
        }
    }

    fn naive_line_column(source: &str, byte_offset: usize) -> LineColumn {
        let bytes = source.as_bytes();
        let clamped = byte_offset.min(bytes.len());
        let mut line = 1u32;
        let mut line_start = 0usize;
        for (index, &byte) in bytes[..clamped].iter().enumerate() {
            if byte == b'\n' {
                line += 1;
                line_start = index + 1;
            }
        }
        let effective_end = if clamped > line_start
            && clamped < bytes.len()
            && bytes[clamped] == b'\n'
            && bytes[clamped - 1] == b'\r'
        {
            clamped - 1
        } else {
            clamped
        };
        LineColumn {
            line,
            column: (effective_end - line_start) as u32 + 1,
        }
    }

    #[test]
    fn resolves_lf_and_crlf_positions_and_line_slices() {
        let line_feed_text = "alpha\nbeta\ngamma";
        let mut cursor = LineCursor::new(line_feed_text);
        assert_eq!(cursor.advance_to(0), LineColumn { line: 1, column: 1 });
        assert_eq!(cursor.current_line_bytes(), b"alpha");
        assert_eq!(cursor.advance_to(5), LineColumn { line: 1, column: 6 });
        assert_eq!(cursor.advance_to(6), LineColumn { line: 2, column: 1 });
        assert_eq!(cursor.current_line_bytes(), b"beta");
        assert_eq!(cursor.advance_to(11), LineColumn { line: 3, column: 1 });
        assert_eq!(cursor.current_line_bytes(), b"gamma");
        assert_eq!(cursor.advance_to(999), LineColumn { line: 3, column: 6 });

        let crlf = "ab\r\ncd\r\nef";
        let mut crlf_cursor = LineCursor::new(crlf);
        assert_eq!(crlf_cursor.advance_to(0), LineColumn { line: 1, column: 1 });
        assert_eq!(crlf_cursor.current_line_bytes(), b"ab");
        assert_eq!(crlf_cursor.advance_to(2), LineColumn { line: 1, column: 3 });
        assert_eq!(crlf_cursor.advance_to(3), LineColumn { line: 1, column: 3 });
        assert_eq!(crlf_cursor.advance_to(4), LineColumn { line: 2, column: 1 });
        assert_eq!(crlf_cursor.current_line_bytes(), b"cd");
        assert_eq!(crlf_cursor.advance_to(8), LineColumn { line: 3, column: 1 });
        assert_eq!(crlf_cursor.current_line_bytes(), b"ef");
    }

    #[test]
    fn byte_columns_and_line_contents_share_the_same_terminators() {
        let source = "é\r\nx\r";
        let mut cursor = LineCursor::new(source);
        for (offset, line, column, contents) in [
            (2, 1, 3, "é"),
            (3, 1, 3, "é"),
            (4, 2, 1, "x\r"),
            (5, 2, 2, "x\r"),
            (usize::MAX, 2, 3, "x\r"),
            (1, 1, 2, "é"),
        ] {
            assert_eq!(cursor.advance_to(offset), LineColumn { line, column });
            assert_eq!(cursor.current_line_bytes(), contents.as_bytes());
        }
    }

    #[test]
    fn handles_empty_source_and_out_of_order_rewind() {
        let mut empty = LineCursor::new("");
        assert_eq!(empty.advance_to(0), LineColumn { line: 1, column: 1 });
        assert_eq!(empty.advance_to(42), LineColumn { line: 1, column: 1 });
        assert_eq!(empty.current_line_bytes(), b"");

        let text = "line one\nline two\r\nline three\n";
        let mut cursor = LineCursor::new(text);
        let offsets = [22, 5, 0, 19, 18, 17, text.len(), 9];
        let mut batch = Vec::new();
        cursor.resolve_batch(&offsets, &mut batch);
        for (&offset, &actual) in offsets.iter().zip(&batch) {
            assert_eq!(actual, naive_line_column(text, offset), "offset {offset}");
            assert_eq!(resolve_line_column(text, offset), actual);
        }
    }

    #[test]
    fn incremental_matches_naive_across_every_byte() {
        let source = "fn main()\r\n{\n    let first = 1;\r\n    let second = 2;\n}\n";
        let mut cursor = LineCursor::new(source);
        for offset in 0..=source.len() {
            assert_eq!(
                cursor.advance_to(offset),
                naive_line_column(source, offset),
                "mismatch at byte {offset}"
            );
        }
    }
}
