// We provide bounded canonical byte framing and domain-separated subject
// fingerprinting under a shared allocation budget.

use super::super::SOURCE_CLOSURE_SUBJECT_FINGERPRINT_DOMAIN;
use super::super::usage::Budget;
use super::super::{CanonicalSourceClosureSubjectError, CanonicalSourceClosureSubjectFingerprint};

pub(in super::super) fn fingerprint(bytes: &[u8]) -> CanonicalSourceClosureSubjectFingerprint {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(SOURCE_CLOSURE_SUBJECT_FINGERPRINT_DOMAIN);
    digest.bytes(bytes);
    CanonicalSourceClosureSubjectFingerprint(digest.finish())
}

pub(super) struct Encoder<'budget> {
    bytes: Vec<u8>, // Empty when `counting` is true.
    length: usize,  // Logical byte count emitted so far, tracked even in `counting` mode.
    budget: &'budget mut Budget,
    maximum: usize,  // Hard record-byte ceiling checked before every write.
    reserved: usize, // Capacity already charged to `budget` and reserved in `bytes`.
    counting: bool,  // Dry-run mode: checks length bounds without allocating or charging `budget`.
    failed: bool, // Sticky latch so callers can stream fixed fields and `check()` once at the end.
}

impl<'budget> Encoder<'budget> {
    pub(super) fn new(budget: &'budget mut Budget, maximum: usize) -> Self {
        Self {
            bytes: Vec::new(),
            length: 0,
            budget,
            maximum,
            reserved: 0,
            counting: false,
            failed: false,
        }
    }

    pub(super) fn counting(budget: &'budget mut Budget, maximum: usize) -> Self {
        Self {
            bytes: Vec::new(),
            length: 0,
            budget,
            maximum,
            reserved: 0,
            counting: true,
            failed: false,
        }
    }

    pub(super) fn scratch(
        &mut self,
        bytes: usize,
    ) -> Result<(), CanonicalSourceClosureSubjectError> {
        self.budget.charge(bytes)
    }

    pub(super) fn check(&self) -> Result<(), CanonicalSourceClosureSubjectError> {
        if self.failed {
            Err(CanonicalSourceClosureSubjectError::new(
                "source-closure encoding exceeds its allocation or record-byte limit",
            ))
        } else {
            Ok(())
        }
    }

    pub(super) fn fixed(&mut self, bytes: &[u8]) {
        if self.failed || bytes.is_empty() {
            return;
        }
        let Some(required) = self
            .length
            .checked_add(bytes.len())
            .filter(|length| *length <= self.maximum)
        else {
            self.failed = true;
            return;
        };
        if self.counting {
            self.length = required;
            return;
        }
        if required > self.reserved {
            let capacity = self
                .reserved
                .saturating_mul(2)
                .max(required)
                .min(self.maximum);
            if self.scratch(capacity - self.reserved).is_err()
                || self
                    .bytes
                    .try_reserve_exact(capacity - self.bytes.len())
                    .is_err()
            {
                self.failed = true;
                return;
            }
            self.reserved = capacity;
        }
        self.bytes.extend_from_slice(bytes);
        self.length = required;
    }

    pub(super) fn byte(&mut self, value: u8) {
        self.fixed(&[value]);
    }

    pub(super) fn u16(&mut self, value: u16) {
        self.fixed(&value.to_le_bytes());
    }

    pub(super) fn u32(&mut self, value: u32) {
        self.fixed(&value.to_le_bytes());
    }

    pub(super) fn count(&mut self, value: usize) -> Result<(), CanonicalSourceClosureSubjectError> {
        self.u32(u32::try_from(value).map_err(|_| {
            CanonicalSourceClosureSubjectError::new("canonical sequence count exceeds u32")
        })?);
        self.check()
    }

    pub(super) fn bytes_bounded(
        &mut self,
        value: &[u8],
        maximum_bytes: usize,
    ) -> Result<(), CanonicalSourceClosureSubjectError> {
        if value.len() > maximum_bytes {
            return Err(CanonicalSourceClosureSubjectError::new(
                "canonical field exceeds its byte limit",
            ));
        }
        self.count(value.len())?;
        if !value.is_empty() {
            self.fixed(value);
        }
        Ok(())
    }

    pub(super) fn finish(self) -> Vec<u8> {
        self.bytes
    }
}
