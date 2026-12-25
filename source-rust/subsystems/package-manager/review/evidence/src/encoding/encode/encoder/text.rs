// Implements canonical text rendering, scope framing, and in-place canonical
// verification (`Writer`) for `Encoder`.

use super::{Encoder, PackageReviewEncodingError};
use crate::encoding::{PackagePolicyRecoveryLimits, PackageReviewEncodingError as Error};
use crate::record::PackagePolicyBaseline;
use std::str::from_utf8;

pub(in crate::encoding) const MAXIMUM_TEXT_BYTES: usize = 32 * 1024 * 1024;

impl PackagePolicyBaseline {
    pub fn canonical_text(&self) -> Result<String, PackageReviewEncodingError> {
        self.canonical_text_with_element_count()
            .map(|(text, _)| text)
    }

    pub(crate) fn canonical_text_with_element_count(
        &self,
    ) -> Result<(String, usize), PackageReviewEncodingError> {
        render_with_element_count(self, Writer::new(MAXIMUM_TEXT_BYTES, None))
    }
}

#[cfg(any(test, feature = "full-policy-recovery"))]
pub(in crate::encoding) fn render(
    policy: &PackagePolicyBaseline,
    writer: Writer<'_>,
) -> Result<String, PackageReviewEncodingError> {
    render_with_element_count(policy, writer).map(|(text, _)| text)
}

fn render_with_element_count(
    policy: &PackagePolicyBaseline,
    writer: Writer<'_>,
) -> Result<(String, usize), PackageReviewEncodingError> {
    let mut encoder = Encoder::policy_text(writer);
    super::super::baseline::framed_policy(&mut encoder, policy)?;
    let remaining = encoder
        .policy_elements
        .expect("policy text bounds aggregate elements");
    let elements = PackagePolicyRecoveryLimits::default().maximum_sequence_elements - remaining;
    encoder.finish_text().map(|text| (text, elements))
}

impl<'text> Encoder<'text> {
    pub(in crate::encoding) fn policy_text(writer: Writer<'text>) -> Self {
        Self {
            text: Some(writer),
            write_binary: false,
            ..Self::policy_bounded(4 * 1024 * 1024)
        }
    }

    pub(in crate::encoding) fn finish_text(self) -> Result<String, PackageReviewEncodingError> {
        self.check()?;
        self.text
            .ok_or_else(|| {
                PackageReviewEncodingError::new("binary encoder requires binary completion")
            })?
            .finish()
    }

    pub(crate) fn field<T>(
        &mut self,
        name: &'static str,
        encode: impl FnOnce(&mut Self) -> Result<T, PackageReviewEncodingError>,
    ) -> Result<T, PackageReviewEncodingError> {
        self.scope("field", name, encode)
    }

    pub(crate) fn record<T>(
        &mut self,
        name: &'static str,
        encode: impl FnOnce(&mut Self) -> Result<T, PackageReviewEncodingError>,
    ) -> Result<T, PackageReviewEncodingError> {
        self.scope("record", name, encode)
    }

    fn scope<T>(
        &mut self,
        kind: &'static str,
        name: &'static str,
        encode: impl FnOnce(&mut Self) -> Result<T, PackageReviewEncodingError>,
    ) -> Result<T, PackageReviewEncodingError> {
        if let Some(text) = &mut self.text {
            text.scope(kind, name);
        }
        let result = encode(self);
        if let Some(text) = &mut self.text {
            text.end();
            if result.is_err() {
                text.fail("package policy text field encoding failed");
            }
        }
        result.and_then(|value| self.check().map(|()| value))
    }
}

// Canonical text markup header, nesting ceiling, and label character predicate shared with bounded recovery.

pub(in crate::encoding) const MAXIMUM_MARKUP_DEPTH: usize = 1024;
const SCOPE_WORDS: usize = MAXIMUM_MARKUP_DEPTH / 64;
pub(in crate::encoding) const HEADER: &str = "omega_package_policy_text 1\n";

pub(in crate::encoding) fn label(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 64
        && value.as_bytes()[0].is_ascii_lowercase()
        && value
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_')
}

// Bounded canonical text writer supporting allocation-free measurement, exact preallocation, and in-place verification against borrowed expected bytes.

pub(in crate::encoding) struct Writer<'text> {
    output: String,
    expected: Option<&'text [u8]>, // When `Some`, verifies emitted bytes in place instead of appending to `output`.
    position: usize, // Total bytes emitted or verified so far; checked against `maximum`.
    maximum: usize,
    permits_scalar: [u64; SCOPE_WORDS], // 1024-bit stack indexed by `depth`: set for `field`/`item`/`option` scopes that accept one scalar.
    has_scalar: [u64; SCOPE_WORDS], // 1024-bit stack indexed by `depth`: set once that scope has emitted its single scalar.
    depth: usize, // Current open-brace nesting level; bounded by `MAXIMUM_MARKUP_DEPTH` (1024).
    error: Option<&'static str>, // First error latches here; checked by `check`/`finish`.
    measure_only: bool, // Counts `position` without allocating `output` (used by `Encoder::row_measure`).
}

impl<'text> Writer<'text> {
    pub(in crate::encoding) fn new(maximum: usize, expected: Option<&'text str>) -> Self {
        let mut writer = Self::empty(maximum, expected);
        writer.append(HEADER);
        writer
    }

    fn empty(maximum: usize, expected: Option<&'text str>) -> Self {
        Self {
            output: String::new(),
            expected: expected.map(str::as_bytes),
            position: 0,
            maximum,
            permits_scalar: [0; SCOPE_WORDS],
            has_scalar: [0; SCOPE_WORDS],
            depth: 0,
            error: None,
            measure_only: false,
        }
    }

    pub(in crate::encoding) fn measured(maximum: usize) -> Self {
        let mut writer = Self::empty(maximum, None);
        writer.measure_only = true;
        writer.append("omega_package_policy_row_text 1\n");
        writer
    }

    pub(in crate::encoding) fn preallocated(length: usize) -> Result<Self, Error> {
        let mut writer = Self::empty(length, None);
        writer
            .output
            .try_reserve_exact(length)
            .map_err(|_| Error::new("package policy row text allocation failed"))?;
        writer.append("omega_package_policy_row_text 1\n");
        Ok(writer)
    }

    pub(in crate::encoding) fn length(&self) -> usize {
        self.position
    }

    pub(in crate::encoding) fn fail(&mut self, message: &'static str) {
        self.error.get_or_insert(message);
    }

    pub(in crate::encoding) fn check(&self) -> Result<(), Error> {
        self.error
            .map_or(Ok(()), |message| Err(Error::new(message)))
    }

    pub(in crate::encoding) fn finish(self) -> Result<String, Error> {
        self.check()?;
        if self.depth != 0
            || self
                .expected
                .is_some_and(|expected| self.position != expected.len())
        {
            return Err(Error::new(
                "package policy text has noncanonical trailing structure",
            ));
        }
        Ok(self.output)
    }

    fn append(&mut self, value: &str) {
        if self.error.is_some() {
            return;
        }
        let Some(end) = self
            .position
            .checked_add(value.len())
            .filter(|end| *end <= self.maximum)
        else {
            self.fail("package policy text exceeds its byte ceiling");
            return;
        };
        if let Some(expected) = self.expected {
            if expected.get(self.position..end) != Some(value.as_bytes()) {
                self.fail("package policy text is not canonical");
                return;
            }
        } else if !self.measure_only {
            if self.output.capacity() - self.output.len() < value.len()
                && self.output.try_reserve(value.len()).is_err()
            {
                self.fail("package policy text allocation failed");
                return;
            }
            self.output.push_str(value);
        }
        self.position = end;
    }

    fn append_parts(&mut self, parts: &[&str]) {
        if self.error.is_some() {
            return;
        }
        if self.expected.is_some() {
            for part in parts {
                self.append(part);
            }
            return;
        }
        let mut total = 0usize;
        for part in parts {
            let Some(next) = total.checked_add(part.len()) else {
                self.fail("package policy text exceeds its byte ceiling");
                return;
            };
            total = next;
        }
        let Some(end) = self
            .position
            .checked_add(total)
            .filter(|end| *end <= self.maximum)
        else {
            self.fail("package policy text exceeds its byte ceiling");
            return;
        };
        if !self.measure_only {
            if self.output.capacity() - self.output.len() < total
                && self.output.try_reserve(total).is_err()
            {
                self.fail("package policy text allocation failed");
                return;
            }
            for part in parts {
                self.output.push_str(part);
            }
        }
        self.position = end;
    }

    fn indent(&mut self) {
        const SPACES: &str = "                                                                ";
        let mut remaining = self.depth * 2;
        if remaining == 0 {
            return;
        }
        if remaining <= SPACES.len() {
            self.append(&SPACES[..remaining]);
            return;
        }
        while remaining > 0 {
            let chunk = remaining.min(SPACES.len());
            self.append(&SPACES[..chunk]);
            remaining -= chunk;
        }
    }

    // Formats decimal digits backward into a 21-byte stack buffer (max `u64`
    // is 20 digits plus an optional trailing `\n`), avoiding `fmt::Write`
    // overhead on every emitted integer and tag.
    fn format_u64_decimal(mut value: u64, suffix: Option<u8>, buffer: &mut [u8; 21]) -> &str {
        let mut start = 20usize;
        if let Some(byte) = suffix {
            buffer[20] = byte;
        }
        let end = if suffix.is_some() { 21 } else { 20 };
        if value == 0 {
            start -= 1;
            buffer[start] = b'0';
        } else {
            while value > 0 {
                start -= 1;
                buffer[start] = b'0' + (value % 10) as u8;
                value /= 10;
            }
        }
        from_utf8(&buffer[start..end]).expect("ASCII digits")
    }

    fn push_scope(&mut self, permits_scalar: bool) {
        if self.depth == MAXIMUM_MARKUP_DEPTH {
            self.fail("package policy text exceeds its markup nesting ceiling");
            return;
        }
        let word = self.depth >> 6;
        let bit = 1u64 << (self.depth & 63);
        if permits_scalar {
            self.permits_scalar[word] |= bit;
        } else {
            self.permits_scalar[word] &= !bit;
        }
        self.has_scalar[word] &= !bit;
        self.depth += 1;
    }

    pub(in crate::encoding) fn end(&mut self) {
        if self.depth == 0 {
            self.fail("package policy text scope underflow");
            return;
        }
        self.depth -= 1;
        self.indent();
        self.append("}\n");
    }

    pub(in crate::encoding) fn scope(&mut self, kind: &'static str, name: &'static str) {
        if !label(name) {
            self.fail("package policy text has an invalid authored field label");
        }
        self.indent();
        self.append_parts(&[kind, " ", name, " {\n"]);
        self.push_scope(kind == "field");
    }

    fn scalar(&mut self) {
        let Some(index) = self.depth.checked_sub(1) else {
            self.fail("package policy text scalar has no named field");
            return;
        };
        let word = index >> 6;
        let bit = 1u64 << (index & 63);
        if (self.permits_scalar[word] & bit) == 0 || (self.has_scalar[word] & bit) != 0 {
            self.fail("package policy text compound value needs named fields");
            return;
        }
        self.has_scalar[word] |= bit;
        self.indent();
    }

    pub(in crate::encoding) fn unsigned_number(&mut self, kind: &'static str, value: u64) {
        self.scalar();
        let mut buffer = [0u8; 21];
        let digits = Self::format_u64_decimal(value, Some(b'\n'), &mut buffer);
        self.append_parts(&[kind, " ", digits]);
    }

    pub(in crate::encoding) fn signed_number(&mut self, kind: &'static str, value: i64) {
        self.scalar();
        let mut buffer = [0u8; 21];
        let digits = Self::format_u64_decimal(value.unsigned_abs(), Some(b'\n'), &mut buffer);
        self.append_parts(&[kind, if value < 0 { " -" } else { " " }, digits]);
    }

    pub(in crate::encoding) fn boolean(&mut self, value: bool) {
        self.scalar();
        self.append(if value { "bool true\n" } else { "bool false\n" });
    }

    pub(in crate::encoding) fn tag(&mut self, name: &'static str, value: u8) {
        if !label(name) {
            self.fail("package policy text has an invalid authored variant label");
        }
        self.scalar();
        let mut buffer = [0u8; 21];
        let digits = Self::format_u64_decimal(u64::from(value), Some(b'\n'), &mut buffer);
        self.append_parts(&["tag ", name, " ", digits]);
    }

    pub(in crate::encoding) fn sequence(&mut self, count: u64) {
        self.scalar();
        let mut buffer = [0u8; 21];
        let digits = Self::format_u64_decimal(count, None, &mut buffer);
        self.append_parts(&["sequence ", digits, " {\n"]);
        self.push_scope(false);
    }

    pub(in crate::encoding) fn item(&mut self) {
        self.indent();
        self.append("item {\n");
        self.push_scope(true);
    }

    pub(in crate::encoding) fn option(&mut self, present: bool) {
        self.scalar();
        if present {
            self.append("option some {\n");
            self.push_scope(true);
        } else {
            self.append("option none\n");
        }
    }

    pub(in crate::encoding) fn bytes(&mut self, kind: &'static str, value: &[u8]) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        self.scalar();
        // 32-byte fixed payloads are cryptographic digests; render them as
        // `digest <64 hex>` in a 72-byte stack buffer (`"digest "` + 64 + `\n`)
        // instead of escaped byte strings.
        if kind == "fixed" && value.len() == 32 {
            let mut buffer = [0u8; 72];
            buffer[..7].copy_from_slice(b"digest ");
            for (index, &byte) in value.iter().enumerate() {
                buffer[7 + index * 2] = HEX[usize::from(byte >> 4)];
                buffer[7 + index * 2 + 1] = HEX[usize::from(byte & 0x0f)];
            }
            buffer[71] = b'\n';
            self.append(from_utf8(&buffer).expect("hex ASCII"));
            return;
        }
        self.append_parts(&[kind, " \""]);
        let mut run_start = 0usize;
        for (index, &byte) in value.iter().enumerate() {
            let needs_escape = matches!(byte, b'"' | b'\\') || !(0x20..=0x7e).contains(&byte);
            if needs_escape {
                if run_start < index {
                    self.append(from_utf8(&value[run_start..index]).expect("ASCII run"));
                }
                match byte {
                    b'"' => self.append("\\\""),
                    b'\\' => self.append("\\\\"),
                    _ => {
                        let esc = [
                            b'\\',
                            b'x',
                            HEX[usize::from(byte >> 4)],
                            HEX[usize::from(byte & 0x0f)],
                        ];
                        self.append(from_utf8(&esc).expect("hex escape ASCII"));
                    }
                }
                run_start = index + 1;
            }
        }
        if run_start < value.len() {
            self.append(from_utf8(&value[run_start..]).expect("ASCII tail"));
        }
        self.append("\"\n");
    }
}
