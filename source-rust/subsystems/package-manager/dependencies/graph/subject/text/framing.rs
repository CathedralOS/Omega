// We format and parse bounded ASCII tokens and lossless quoted byte strings for
// canonical source-closure text records. Sequence counts are checked against
// remaining framing bytes before reserving semantic collections.

use super::super::usage::Budget;
use super::Error;

pub(super) struct Writer<'expected> {
    text: String,                     // Empty in verifying mode (`expected.is_some()`).
    maximum: usize, // Hard ceiling on total emitted bytes (`maximum_record_bytes`).
    expected: Option<&'expected str>, // When `Some`, compare emitted bytes in place instead of allocating.
    position: usize,                  // Bytes written or verified so far.
    reserved: usize, // Capacity already charged to `budget` and reserved in `text`.
    pub(super) budget: Budget,
}

impl<'expected> Writer<'expected> {
    pub(super) fn new(maximum: usize, budget: Budget) -> Self {
        Self {
            text: String::new(),
            maximum,
            expected: None,
            position: 0,
            reserved: 0,
            budget,
        }
    }

    pub(super) fn verifying(maximum: usize, expected: &'expected str, budget: Budget) -> Self {
        Self {
            expected: Some(expected),
            ..Self::new(maximum, budget)
        }
    }

    fn append(&mut self, text: &str) -> Result<(), Error> {
        let end = self
            .position
            .checked_add(text.len())
            .filter(|length| *length <= self.maximum)
            .ok_or_else(|| Error::new("source-closure text exceeds its record-byte limit"))?;
        if let Some(expected) = self.expected {
            if expected.as_bytes().get(self.position..end) != Some(text.as_bytes()) {
                return Err(Error::new("source-closure text is not canonical"));
            }
        } else {
            if end > self.reserved {
                let capacity = self.reserved.saturating_mul(2).max(end).min(self.maximum);
                self.budget.charge(capacity - self.reserved)?;
                self.text
                    .try_reserve_exact(capacity - self.text.len())
                    .map_err(|_| Error::new("source-closure text allocation failed"))?;
                self.reserved = capacity;
            }
            self.text.push_str(text);
        }
        self.position = end;
        Ok(())
    }

    pub(super) fn row(&mut self, label: &str, values: &[&[u8]]) -> Result<(), Error> {
        self.append(label)?;
        const HEX: &[u8; 16] = b"0123456789abcdef";
        for value in values {
            self.append(" \"")?;
            let mut cursor = 0usize;
            while cursor < value.len() {
                let run_start = cursor;
                while cursor < value.len()
                    && matches!(value[cursor], 0x20..=0x7e)
                    && !matches!(value[cursor], b'"' | b'\\')
                {
                    cursor += 1;
                }
                if cursor > run_start {
                    self.append(
                        std::str::from_utf8(&value[run_start..cursor]).expect("ASCII byte run"),
                    )?;
                }
                if cursor < value.len() {
                    let byte = value[cursor];
                    cursor += 1;
                    match byte {
                        b'"' => self.append("\\\"")?,
                        b'\\' => self.append("\\\\")?,
                        _ => {
                            let escaped = [
                                b'\\',
                                b'x',
                                HEX[usize::from(byte >> 4)],
                                HEX[usize::from(byte & 15)],
                            ];
                            self.append(std::str::from_utf8(&escaped).expect("ASCII escape"))?;
                        }
                    }
                }
            }
            self.append("\"")?;
        }
        self.append("\n")
    }

    pub(super) fn number(&mut self, label: &str, value: usize) -> Result<(), Error> {
        self.append(label)?;
        self.append(" ")?;
        let mut digits = [0u8; 20];
        let mut cursor = digits.len();
        let mut remainder = value;
        loop {
            cursor -= 1;
            digits[cursor] = b'0' + u8::try_from(remainder % 10).expect("decimal digit");
            remainder /= 10;
            if remainder == 0 {
                break;
            }
        }
        self.append(std::str::from_utf8(&digits[cursor..]).expect("ASCII decimal"))?;
        self.append("\n")
    }

    pub(super) fn finish(self) -> Result<(String, Budget), Error> {
        if self
            .expected
            .is_some_and(|expected| expected.len() != self.position)
        {
            return Err(Error::new("source-closure text is not canonical"));
        }
        Ok((self.text, self.budget))
    }
}

pub(super) struct Reader<'text> {
    text: &'text [u8], // Validated to be `<= maximum` at construction.
    position: usize,   // Current byte offset into `text`.
    pub(super) budget: Budget,
}

impl<'text> Reader<'text> {
    pub(super) fn new(text: &'text str, maximum: usize, budget: Budget) -> Result<Self, Error> {
        if text.len() > maximum {
            return Err(Error::new(
                "source-closure text exceeds its record-byte limit",
            ));
        }
        Ok(Self {
            text: text.as_bytes(),
            position: 0,
            budget,
        })
    }

    fn whitespace(&mut self) {
        while self
            .text
            .get(self.position)
            .is_some_and(u8::is_ascii_whitespace)
        {
            self.position += 1;
        }
    }

    pub(super) fn atom(&mut self) -> Result<&'text str, Error> {
        self.whitespace();
        let start = self.position;
        while self
            .text
            .get(self.position)
            .is_some_and(|byte| byte.is_ascii_graphic() && *byte != b'"')
        {
            self.position += 1;
            if self.position - start > 64 {
                return Err(Error::new("source-closure text token exceeds its limit"));
            }
        }
        if start == self.position {
            return Err(Error::new("expected source-closure text token"));
        }
        std::str::from_utf8(&self.text[start..self.position])
            .map_err(|_| Error::new("invalid source-closure text token"))
    }

    pub(super) fn expect(&mut self, expected: &str) -> Result<(), Error> {
        if self.atom()? == expected {
            Ok(())
        } else {
            Err(Error::new(
                "unexpected source-closure text field or version",
            ))
        }
    }

    pub(super) fn number(&mut self, maximum: usize) -> Result<usize, Error> {
        let token = self.atom()?;
        if token.is_empty() {
            return Err(Error::new("invalid source-closure text count"));
        }
        let mut value = 0usize;
        let mut overflowed = false;
        for byte in token.bytes() {
            if !byte.is_ascii_digit() {
                return Err(Error::new("invalid source-closure text count"));
            }
            if !overflowed {
                match value
                    .checked_mul(10)
                    .and_then(|shifted| shifted.checked_add(usize::from(byte - b'0')))
                {
                    Some(next) => value = next,
                    None => overflowed = true,
                }
            }
        }
        if overflowed {
            return Err(Error::new("source-closure text count overflows"));
        }
        if value > maximum {
            return Err(Error::new("source-closure text count exceeds its limit"));
        }
        Ok(value)
    }

    pub(super) fn count(&mut self, maximum: usize) -> Result<usize, Error> {
        let count = self.number(maximum)?;
        if count > self.text.len() - self.position {
            return Err(Error::new(
                "source-closure text count exceeds remaining framing",
            ));
        }
        Ok(count)
    }

    pub(super) fn bytes(&mut self, maximum: usize) -> Result<Vec<u8>, Error> {
        self.whitespace();
        if self.text.get(self.position) != Some(&b'"') {
            return Err(Error::new("expected quoted source-closure byte string"));
        }
        self.position += 1;
        // :TwoPassQuotedDecode — First pass counts decoded bytes and enforces
        // `maximum` before charging `budget`. If `end - 1 - start == length`,
        // the slice had no escape sequences and we copy or borrow it directly
        // instead of re-decoding byte by byte.
        let start = self.position;
        let mut length = 0usize;
        while self.decoded_byte()?.is_some() {
            if length == maximum {
                return Err(Error::new(
                    "source-closure text field exceeds its byte limit",
                ));
            }
            length += 1;
        }
        let end = self.position;
        let mut bytes = self.budget.reserve(length)?;
        if end - 1 - start == length {
            bytes.extend_from_slice(&self.text[start..start + length]);
        } else {
            self.position = start;
            while let Some(byte) = self.decoded_byte()? {
                bytes.push(byte);
            }
        }
        Ok(bytes)
    }

    fn decoded_byte(&mut self) -> Result<Option<u8>, Error> {
        let byte = self.take()?;
        let decoded = match byte {
            b'"' => return Ok(None),
            b'\\' => match self.take()? {
                b'"' => b'"',
                b'\\' => b'\\',
                b'x' => {
                    let high = hex(self.take()?)?;
                    (high << 4) | hex(self.take()?)?
                }
                _ => return Err(Error::new("invalid source-closure byte escape")),
            },
            0x20..=0x7e => byte,
            _ => return Err(Error::new("unescaped source-closure byte")),
        };
        Ok(Some(decoded))
    }

    fn take(&mut self) -> Result<u8, Error> {
        let byte = self
            .text
            .get(self.position)
            .copied()
            .ok_or_else(|| Error::new("truncated source-closure text"))?;
        self.position += 1;
        Ok(byte)
    }

    pub(super) fn string(&mut self, maximum: usize) -> Result<String, Error> {
        String::from_utf8(self.bytes(maximum)?)
            .map_err(|_| Error::new("source-closure identity or request requires UTF-8"))
    }

    pub(super) fn borrowed_or_owned_str(
        &mut self,
        maximum: usize,
    ) -> Result<std::borrow::Cow<'text, str>, Error> {
        self.whitespace();
        if self.text.get(self.position) != Some(&b'"') {
            return Err(Error::new("expected quoted source-closure byte string"));
        }
        self.position += 1;
        // :TwoPassQuotedDecode
        let start = self.position;
        let mut length = 0usize;
        while self.decoded_byte()?.is_some() {
            if length == maximum {
                return Err(Error::new(
                    "source-closure text field exceeds its byte limit",
                ));
            }
            length += 1;
        }
        let end = self.position;
        if end - 1 - start == length {
            let text = std::str::from_utf8(&self.text[start..start + length])
                .map_err(|_| Error::new("source-closure identity or request requires UTF-8"))?;
            return Ok(std::borrow::Cow::Borrowed(text));
        }
        let mut bytes = self.budget.reserve(length)?;
        self.position = start;
        while let Some(byte) = self.decoded_byte()? {
            bytes.push(byte);
        }
        let text = String::from_utf8(bytes)
            .map_err(|_| Error::new("source-closure identity or request requires UTF-8"))?;
        Ok(std::borrow::Cow::Owned(text))
    }

    pub(super) fn finish(&mut self) -> Result<(), Error> {
        self.whitespace();
        if self.position == self.text.len() {
            Ok(())
        } else {
            Err(Error::new("trailing source-closure text"))
        }
    }
}

pub(super) fn encode_hex32(digest: &[u8; 32]) -> [u8; 64] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = [0u8; 64];
    for (index, &byte) in digest.iter().enumerate() {
        encoded[index * 2] = HEX[usize::from(byte >> 4)];
        encoded[index * 2 + 1] = HEX[usize::from(byte & 0x0f)];
    }
    encoded
}

fn hex(byte: u8) -> Result<u8, Error> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err(Error::new("invalid lowercase hexadecimal byte escape")),
    }
}
