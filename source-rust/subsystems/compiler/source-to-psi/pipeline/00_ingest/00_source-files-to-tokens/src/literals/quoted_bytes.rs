// Validates and decodes double-quoted byte literals in one pass, sharing delimiter and
// escape rules between payload-emitting and validation-only lexers.

use diagnostics::LexRefusalKind;
use source_text::Span;

use crate::{ByteScanner, LexError};

impl ByteScanner<'_> {
    /// Both deferred indexes supply exactly one validated token spelling.
    /// Keep the scanner bounded to that token, even at a chunk boundary.
    #[inline]
    pub(crate) fn decode_literal_bytes(spelling: &str, decoded_bytes: &mut Vec<u8>) -> Option<()> {
        if !spelling.starts_with('"') {
            return None;
        }
        decoded_bytes.clear();
        ByteScanner::at(spelling, 1)
            .scan_quoted(0, decoded_bytes)
            .ok()?;
        Some(())
    }

    pub(crate) fn scan_quoted(
        &mut self,
        start: usize,
        output_bytes: &mut Vec<u8>,
    ) -> Result<Span, LexError> {
        self.scan_quoted_into(start, |bytes| output_bytes.extend_from_slice(bytes))
    }

    /// Bitmask and offset indexing need the same spans and refusals, but no payload.
    pub(crate) fn scan_quoted_validate(&mut self, start: usize) -> Result<Span, LexError> {
        self.scan_quoted_into(start, |_| {})
    }

    // `find_byte4` jumps straight to the next `"`, `\`, `\n`, or `\r` so unescaped runs
    // copy (or, in validation-only mode, discard) in bulk.
    fn scan_quoted_into(
        &mut self,
        start: usize,
        mut emit: impl FnMut(&[u8]),
    ) -> Result<Span, LexError> {
        let bytes = self.source.as_bytes();
        while self.offset < bytes.len() {
            let rest = &bytes[self.offset..];
            let next = crate::find_byte4(b'"', b'\\', b'\n', b'\r', rest).unwrap_or(rest.len());
            emit(&rest[..next]);
            self.offset += next;
            let Some(&delimiter) = bytes.get(self.offset) else {
                break;
            };
            match delimiter {
                b'"' => {
                    self.offset += 1;
                    return Ok(Span::new(start, self.offset));
                }
                b'\n' | b'\r' => {
                    return Err(LexError::outside_lexical_profile(Span::new(
                        self.offset,
                        self.offset + 1,
                    )));
                }
                b'\\' => {
                    let (decoded, after) = read_escape(self.source, self.offset, start)?;
                    emit(&[decoded]);
                    self.offset = after;
                }
                _ => unreachable!(),
            }
        }
        Err(LexError::new(
            LexRefusalKind::UnterminatedStringLiteral,
            "unterminated string literal",
            Span::new(start, self.offset),
        ))
    }
}

/// Returns the decoded byte and the offset of the next source byte.
fn read_escape(source: &str, slash: usize, string_start: usize) -> Result<(u8, usize), LexError> {
    let bytes = source.as_bytes();
    let Some(&escaped) = bytes.get(slash + 1) else {
        return Err(LexError::new(
            LexRefusalKind::UnterminatedStringEscape,
            "unterminated string escape",
            Span::new(string_start, bytes.len()),
        ));
    };
    let byte = match escaped {
        b'"' | b'\\' => escaped,
        b'n' => b'\n',
        b'r' => b'\r',
        b't' => b'\t',
        b'0' => 0,
        b'x' => {
            let mut value = 0;
            for offset in slash + 2..slash + 4 {
                let Some(&digit) = bytes.get(offset) else {
                    return Err(LexError::new(
                        LexRefusalKind::UnterminatedHexEscape,
                        "unterminated hex escape",
                        Span::new(string_start, bytes.len()),
                    ));
                };
                let nibble = match digit {
                    b'0'..=b'9' => digit - b'0',
                    b'a'..=b'f' => digit - b'a' + 10,
                    b'A'..=b'F' => digit - b'A' + 10,
                    _ => {
                        let character = source[offset..].chars().next().unwrap();
                        return Err(LexError::new(
                            LexRefusalKind::InvalidHexEscapeDigit,
                            "invalid hex escape digit",
                            Span::new(offset, offset + character.len_utf8()),
                        ));
                    }
                };
                value = (value << 4) | nibble;
            }
            return Ok((value, slash + 4));
        }
        b'u' => {
            return Err(LexError::outside_lexical_profile(Span::new(
                slash,
                slash + 2,
            )));
        }
        _ => {
            let character = source[slash + 1..].chars().next().unwrap();
            return Err(LexError::new(
                LexRefusalKind::UnsupportedEscapeSequence,
                format!("unsupported escape sequence `\\{character}`"),
                Span::new(slash, slash + 1 + character.len_utf8()),
            ));
        }
    };
    Ok((byte, slash + 2))
}
