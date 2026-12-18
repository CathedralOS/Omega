// Scans numeric literal boundaries—radix prefixes, underscore-separated digits, fractional
// parts, exponents, and trailing identifier suffixes—without assigning a value type.

use tokens::{FloatLiteralKind, IntegerLiteralKind, NumericBase, NumericLiteralKind, TokenKind};

use crate::{ByteScanner, is_identifier_continue, is_identifier_start};

impl ByteScanner<'_> {
    pub(crate) fn scan_number(&mut self, first: u8) -> TokenKind {
        let base = match (first, self.peek()) {
            (b'0', Some(b'b' | b'B')) => NumericBase::Binary,
            (b'0', Some(b'o' | b'O')) => NumericBase::Octal,
            (b'0', Some(b'x' | b'X')) => NumericBase::Hexadecimal,
            _ => NumericBase::Decimal,
        };
        if base != NumericBase::Decimal {
            self.offset += 1;
        }
        let saw_digit = self.scan_digits(base);

        // Only consume `.` as a decimal point when it does not start `..` (range) or
        // `.ident` (member/method access), so `1..2` and `1.foo` keep an integer token.
        let mut is_float = first == b'.';
        if base == NumericBase::Decimal
            && !is_float
            && self.peek() == Some(b'.')
            && !self
                .peek_ahead(1)
                .is_some_and(|next| next == b'.' || is_identifier_start(next))
        {
            is_float = true;
            self.offset += 1;
            self.scan_digits(NumericBase::Decimal);
        }

        let has_exponent = base == NumericBase::Decimal && matches!(self.peek(), Some(b'e' | b'E'));
        let empty_exponent = if has_exponent {
            self.offset += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.offset += 1;
            }
            !self.scan_digits(NumericBase::Decimal)
        } else {
            false
        };

        let has_suffix = self.peek().is_some_and(is_identifier_start);
        if has_suffix {
            let bytes = self.source.as_bytes();
            let mut offset = self.offset + 1;
            while offset < bytes.len() && is_identifier_continue(bytes[offset]) {
                offset += 1;
            }
            self.offset = offset;
        }

        let kind = if is_float || has_exponent {
            NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent,
                empty_exponent,
                has_suffix,
            })
        } else {
            NumericLiteralKind::Integer(IntegerLiteralKind {
                base,
                empty_digits: base != NumericBase::Decimal && !saw_digit,
                has_suffix,
            })
        };
        TokenKind::NumericLiteral(kind)
    }

    fn scan_digits(&mut self, base: NumericBase) -> bool {
        #[inline(always)]
        fn scan_matching(bytes: &[u8], offset: &mut usize, is_digit: impl Fn(u8) -> bool) -> bool {
            let mut cursor = *offset;
            let mut saw_digit = false;
            while cursor < bytes.len() {
                let byte = bytes[cursor];
                if byte != b'_' {
                    if !is_digit(byte) {
                        break;
                    }
                    saw_digit = true;
                }
                cursor += 1;
            }
            *offset = cursor;
            saw_digit
        }

        let bytes = self.source.as_bytes();
        match base {
            NumericBase::Binary => {
                scan_matching(bytes, &mut self.offset, |byte| matches!(byte, b'0' | b'1'))
            }
            NumericBase::Octal => {
                scan_matching(bytes, &mut self.offset, |byte| matches!(byte, b'0'..=b'7'))
            }
            NumericBase::Decimal => {
                scan_matching(bytes, &mut self.offset, |byte| byte.is_ascii_digit())
            }
            NumericBase::Hexadecimal => {
                scan_matching(bytes, &mut self.offset, |byte| byte.is_ascii_hexdigit())
            }
        }
    }
}
