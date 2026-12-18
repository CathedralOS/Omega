// We provide the length-delimited ASCII row and section framing shared by
// `omega.lock` and pending package proposals, parameterized by each format's
// own error table and optional section-trailing LF.

use std::fmt::{self, Write};

/// One refusal per failure point, in the error type of the owning format.
pub(crate) struct FramingErrors<E: 'static> {
    pub(crate) byte_limit: E,
    pub(crate) allocation: E,
    pub(crate) missing_line: E,
    pub(crate) unexpected_line: E,
    pub(crate) malformed_field: E,
    pub(crate) unexpected_field: E,
    pub(crate) noncanonical_count: E,
    pub(crate) count_overflow: E,
    pub(crate) count_limit: E,
    pub(crate) section_length: E,
    pub(crate) missing_section_terminator: E,
    pub(crate) trailing_bytes: E,
}

/// A framed text format: its refusals and whether each section payload is
/// followed by an LF.
pub(crate) struct Framing<E: 'static> {
    pub(crate) errors: FramingErrors<E>,
    pub(crate) section_terminator: bool,
}

const INITIAL_BUFFER_CAPACITY: usize = 256;
const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

pub(crate) struct Writer<E: Clone + 'static> {
    output: String,
    maximum: usize, // Hard byte ceiling enforced before every append or reserve.
    framing: &'static Framing<E>,
    error: Option<E>, // Latches the first failure from `fmt::Write::write_str`, since `fmt::Error` carries no payload.
}

impl<E: Clone + 'static> Writer<E> {
    pub(crate) fn new(framing: &'static Framing<E>, maximum: usize) -> Self {
        Self {
            output: String::new(),
            maximum,
            framing,
            error: None,
        }
    }

    #[inline]
    fn reserve_additional(&mut self, additional: usize) -> Result<(), E> {
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        let errors = &self.framing.errors;
        let Some(required) = self
            .output
            .len()
            .checked_add(additional)
            .filter(|count| *count <= self.maximum)
        else {
            return Err(errors.byte_limit.clone());
        };
        if required > self.output.capacity() {
            let target = self
                .output
                .capacity()
                .saturating_mul(2)
                .max(INITIAL_BUFFER_CAPACITY)
                .max(required)
                .min(self.maximum);
            self.output
                .try_reserve_exact(target - self.output.len())
                .map_err(|_| errors.allocation.clone())?;
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn append(&mut self, text: &str) -> Result<(), E> {
        self.reserve_additional(text.len())?;
        self.output.push_str(text);
        Ok(())
    }

    #[inline]
    pub(crate) fn row_str(&mut self, label: &str, value: &str) -> Result<(), E> {
        let Some(total) = label
            .len()
            .checked_add(1)
            .and_then(|count| count.checked_add(value.len()))
            .and_then(|count| count.checked_add(1))
        else {
            return Err(self.framing.errors.byte_limit.clone());
        };
        self.reserve_additional(total)?;
        self.output.push_str(label);
        self.output.push(' ');
        self.output.push_str(value);
        self.output.push('\n');
        Ok(())
    }

    #[inline]
    pub(crate) fn row_usize(&mut self, label: &str, value: usize) -> Result<(), E> {
        let mut decimal_buffer = [0u8; 20];
        let text = format_usize(value, &mut decimal_buffer);
        self.row_str(label, text)
    }

    #[inline]
    pub(crate) fn row_hex(&mut self, label: &str, bytes: &[u8]) -> Result<(), E> {
        let Some(total) = bytes
            .len()
            .checked_mul(2)
            .and_then(|hex_len| label.len().checked_add(1)?.checked_add(hex_len))
            .and_then(|count| count.checked_add(1))
        else {
            return Err(self.framing.errors.byte_limit.clone());
        };
        self.reserve_additional(total)?;
        self.output.push_str(label);
        self.output.push(' ');
        let mut hex_buf = [0u8; 64];
        for chunk in bytes.chunks(32) {
            for (index, &byte) in chunk.iter().enumerate() {
                hex_buf[index * 2] = HEX_LOWER[usize::from(byte >> 4)];
                hex_buf[index * 2 + 1] = HEX_LOWER[usize::from(byte & 0x0f)];
            }
            let text = std::str::from_utf8(&hex_buf[..chunk.len() * 2])
                .expect("ASCII hex digits are valid UTF-8");
            self.output.push_str(text);
        }
        self.output.push('\n');
        Ok(())
    }

    pub(crate) fn row(&mut self, label: &str, value: impl fmt::Display) -> Result<(), E> {
        if writeln!(self, "{label} {value}").is_err() {
            return Err(self
                .error
                .clone()
                .unwrap_or_else(|| self.framing.errors.missing_line.clone()));
        }
        Ok(())
    }

    pub(crate) fn section(&mut self, label: &str, text: &str) -> Result<(), E> {
        let mut decimal_buffer = [0u8; 20];
        let length_text = format_usize(text.len(), &mut decimal_buffer);
        let terminator_bytes = usize::from(self.framing.section_terminator);
        let Some(total) = label
            .len()
            .checked_add(1)
            .and_then(|count| count.checked_add(length_text.len()))
            .and_then(|count| count.checked_add(1))
            .and_then(|count| count.checked_add(text.len()))
            .and_then(|count| count.checked_add(terminator_bytes))
        else {
            return Err(self.framing.errors.byte_limit.clone());
        };
        self.reserve_additional(total)?;
        self.output.push_str(label);
        self.output.push(' ');
        self.output.push_str(length_text);
        self.output.push('\n');
        self.output.push_str(text);
        if self.framing.section_terminator {
            self.output.push('\n');
        }
        Ok(())
    }

    pub(crate) fn finish(self) -> Result<String, E> {
        self.error.map_or(Ok(self.output), Err)
    }
}

#[inline]
fn format_usize(mut value: usize, buffer: &mut [u8; 20]) -> &str {
    let mut cursor = buffer.len();
    loop {
        cursor -= 1;
        buffer[cursor] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    std::str::from_utf8(&buffer[cursor..]).expect("ASCII decimal digits are valid UTF-8")
}

impl<E: Clone + 'static> Write for Writer<E> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if let Err(error) = self.append(text) {
            self.error = Some(error);
            Err(fmt::Error)
        } else {
            Ok(())
        }
    }
}

pub(crate) struct Reader<'text, E: Clone + 'static> {
    remaining: &'text str,
    framing: &'static Framing<E>,
}

impl<'text, E: Clone + 'static> Reader<'text, E> {
    pub(crate) fn new(framing: &'static Framing<E>, remaining: &'text str) -> Self {
        Self { remaining, framing }
    }

    fn errors(&self) -> &'static FramingErrors<E> {
        &self.framing.errors
    }

    #[inline]
    pub(crate) fn line(&mut self) -> Result<&'text str, E> {
        let (line, remaining) = self
            .remaining
            .split_once('\n')
            .ok_or_else(|| self.errors().missing_line.clone())?;
        self.remaining = remaining;
        Ok(line)
    }

    #[inline]
    pub(crate) fn expect(&mut self, expected: &str) -> Result<(), E> {
        if self.line()? == expected {
            Ok(())
        } else {
            Err(self.errors().unexpected_line.clone())
        }
    }

    #[inline]
    pub(crate) fn field(&mut self, label: &str) -> Result<&'text str, E> {
        let line = self.line()?;
        let (found, value) = line
            .split_once(' ')
            .ok_or_else(|| self.errors().malformed_field.clone())?;
        if found == label && !value.is_empty() {
            Ok(value)
        } else {
            Err(self.errors().unexpected_field.clone())
        }
    }

    #[inline]
    pub(crate) fn count(&mut self, label: &str, maximum: usize) -> Result<usize, E> {
        let number = self.field(label)?;
        let errors = self.errors();
        let bytes = number.as_bytes();
        if bytes.len() > 20 || (bytes.len() > 1 && bytes[0] == b'0') {
            return Err(errors.noncanonical_count.clone());
        }
        // Up to 19 decimal digits cannot overflow a 64-bit `usize`, so we parse
        // them without per-digit checked arithmetic; 20-digit inputs fall
        // through to checked math so `u64::MAX` succeeds while true overflows
        // report `count_overflow`.
        let mut parsed = if usize::BITS >= 64 && bytes.len() <= 19 {
            let mut value = 0usize;
            for &byte in bytes {
                if !byte.is_ascii_digit() {
                    return Err(errors.noncanonical_count.clone());
                }
                value = value * 10 + usize::from(byte - b'0');
            }
            Some(value)
        } else {
            let mut value = Some(0usize);
            for &byte in bytes {
                if !byte.is_ascii_digit() {
                    return Err(errors.noncanonical_count.clone());
                }
                value = value.and_then(|current| {
                    current
                        .checked_mul(10)
                        .and_then(|scaled| scaled.checked_add(usize::from(byte - b'0')))
                });
            }
            value
        };
        let number = parsed.take().ok_or_else(|| errors.count_overflow.clone())?;
        if number > maximum {
            return Err(errors.count_limit.clone());
        }
        Ok(number)
    }

    #[inline]
    pub(crate) fn section(&mut self, label: &str, maximum: usize) -> Result<&'text str, E> {
        let count = self.count(label, maximum)?;
        let errors = self.errors();
        let (section, mut remaining) = self
            .remaining
            .split_at_checked(count)
            .ok_or_else(|| errors.section_length.clone())?;
        if self.framing.section_terminator {
            remaining = remaining
                .strip_prefix('\n')
                .ok_or_else(|| errors.missing_section_terminator.clone())?;
        }
        self.remaining = remaining;
        Ok(section)
    }

    pub(crate) fn finish(self) -> Result<(), E> {
        if self.remaining.is_empty() {
            Ok(())
        } else {
            Err(self.errors().trailing_bytes.clone())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum TestErr {
        ByteLimit,
        Alloc,
        MissingLine,
        UnexpectedLine,
        MalformedField,
        UnexpectedField,
        Noncanonical,
        Overflow,
        Limit,
        SectionLen,
        MissingTerminator,
        Trailing,
    }

    static PLAIN: Framing<TestErr> = Framing {
        errors: FramingErrors {
            byte_limit: TestErr::ByteLimit,
            allocation: TestErr::Alloc,
            missing_line: TestErr::MissingLine,
            unexpected_line: TestErr::UnexpectedLine,
            malformed_field: TestErr::MalformedField,
            unexpected_field: TestErr::UnexpectedField,
            noncanonical_count: TestErr::Noncanonical,
            count_overflow: TestErr::Overflow,
            count_limit: TestErr::Limit,
            section_length: TestErr::SectionLen,
            missing_section_terminator: TestErr::MissingTerminator,
            trailing_bytes: TestErr::Trailing,
        },
        section_terminator: false,
    };

    static TERMINATED: Framing<TestErr> = Framing {
        errors: FramingErrors {
            byte_limit: TestErr::ByteLimit,
            allocation: TestErr::Alloc,
            missing_line: TestErr::MissingLine,
            unexpected_line: TestErr::UnexpectedLine,
            malformed_field: TestErr::MalformedField,
            unexpected_field: TestErr::UnexpectedField,
            noncanonical_count: TestErr::Noncanonical,
            count_overflow: TestErr::Overflow,
            count_limit: TestErr::Limit,
            section_length: TestErr::SectionLen,
            missing_section_terminator: TestErr::MissingTerminator,
            trailing_bytes: TestErr::Trailing,
        },
        section_terminator: true,
    };

    #[test]
    fn writer_and_reader_roundtrip_sections_and_enforce_count_errors() {
        for framing in [&PLAIN, &TERMINATED] {
            let mut writer = Writer::new(framing, 128);
            writer.row("count", 0usize).unwrap();
            writer.section("empty", "").unwrap();
            writer.section("body", "hello\nworld").unwrap();
            writer.append("end\n").unwrap();
            let encoded = writer.finish().unwrap();

            let mut reader = Reader::new(framing, &encoded);
            assert_eq!(reader.count("count", 10).unwrap(), 0);
            assert_eq!(reader.section("empty", 16).unwrap(), "");
            assert_eq!(reader.section("body", 16).unwrap(), "hello\nworld");
            reader.expect("end").unwrap();
            reader.finish().unwrap();
        }

        let mut tight = Writer::new(&PLAIN, 10);
        assert_eq!(tight.section("body", "0123456789"), Err(TestErr::ByteLimit));

        let mut noncanon_overflow = Reader::new(&PLAIN, "n 9999999999999999999a\n");
        assert_eq!(
            noncanon_overflow.count("n", usize::MAX),
            Err(TestErr::Noncanonical)
        );
        let mut overflow = Reader::new(&PLAIN, "n 99999999999999999999\n");
        assert_eq!(overflow.count("n", usize::MAX), Err(TestErr::Overflow));
        let mut max_ok = Reader::new(&PLAIN, "n 18446744073709551615\n");
        assert_eq!(max_ok.count("n", usize::MAX), Ok(usize::MAX));
    }

    #[test]
    fn direct_row_writers_match_display_output_and_enforce_limits() {
        let digest = [0x0au8; 32];
        let long_bytes: Vec<u8> = (0u8..40u8).collect();

        let mut direct = Writer::new(&PLAIN, 512);
        direct.row_str("kind", "update").unwrap();
        direct.row_usize("count", 42).unwrap();
        direct.row_hex("empty", &[]).unwrap();
        direct.row_hex("digest", &digest).unwrap();
        direct.row_hex("long", &long_bytes).unwrap();
        let encoded = direct.finish().unwrap();

        let mut expected = Writer::new(&PLAIN, 512);
        expected.row("kind", "update").unwrap();
        expected.row("count", 42usize).unwrap();
        expected.row("empty", crate::Hex(&[])).unwrap();
        expected.row("digest", crate::Hex(&digest)).unwrap();
        expected.row("long", crate::Hex(&long_bytes)).unwrap();
        assert_eq!(encoded, expected.finish().unwrap());

        let mut tight_str = Writer::new(&PLAIN, 6);
        assert_eq!(tight_str.row_str("k", "12345"), Err(TestErr::ByteLimit));
        let mut tight_usize = Writer::new(&PLAIN, 4);
        assert_eq!(tight_usize.row_usize("n", 100), Err(TestErr::ByteLimit));
        let mut tight_hex = Writer::new(&PLAIN, 5);
        assert_eq!(tight_hex.row_hex("h", &[1, 2]), Err(TestErr::ByteLimit));
    }
}
