// Multi-mode bounded encoder driving binary serialization, canonical text
// rendering, two-pass policy-row emission, and package-membership traversal.
//
// Every encoder function in `encode` writes through `Encoder<'text>`, which
// switches behavior via its active sinks:
// - Binary mode (`write_binary = true`, `text = None`): appends little-endian
//   bytes into `output` using fallible `try_reserve` under `maximum_bytes`.
// - Text mode (`text = Some(_)`, `write_binary = false`, in `text.rs`): emits
//   structured markup while still enforcing the binary byte, element, and depth
//   ceilings.
// - Policy-row mode (`policy_rows.rs`): first runs with `write_binary = false`
//   and a measuring text writer to compute exact lengths without allocating,
//   then preallocates exact buffers and emits binary and text together.
// - Membership mode (`membership = Some(_)`, `write_binary = false`, in
//   `membership.rs`): skips byte output and forwards every package, nominal,
//   and type identity to an `Observer`.

// Scope boundary: `Encoder` enforces byte, aggregate sequence-element, and
// recursion-depth ceilings fail-closed (latching `exceeded` on any overflow or
// allocation failure), but does not interpret or validate policy semantics
// beyond delegating identity hooks to `membership`.

use super::PackageReviewEncodingError;
use semantic_vocabulary::PackageKeyIdentity;

mod membership;
mod policy_rows;
mod scalars;
pub(in crate::encoding) mod text;

pub(crate) struct Encoder<'text> {
    // Active output sinks and observer hooks.
    output: Vec<u8>,
    text: Option<text::Writer<'text>>,
    membership: Option<&'text mut dyn super::membership::Observer>,
    membership_error: Option<crate::encoding::PackagePolicyMembershipError>, // First observer error latches here so unwinding preserves the root cause.
    // Resource budgets and latched failure state.
    encoded_bytes: usize, // Binary bytes accounted for so far, even when `write_binary` is false.
    maximum_bytes: usize,
    exceeded: bool, // Latched on byte-ceiling overflow or `try_reserve` failure; checked by `check`/`finish`.
    write_binary: bool, // False during text-only, measurement, and membership-observer passes.
    policy_elements: Option<usize>, // Remaining aggregate sequence/nested element budget; `None` when unbounded.
    policy_depth: usize,
    maximum_policy_depth: usize,
}

impl<'text> Encoder<'text> {
    pub(crate) fn bounded(maximum_bytes: usize) -> Self {
        Self {
            output: Vec::new(),
            text: None,
            membership: None,
            membership_error: None,
            encoded_bytes: 0,
            maximum_bytes,
            exceeded: false,
            write_binary: true,
            policy_elements: None,
            policy_depth: 0,
            maximum_policy_depth: 0,
        }
    }

    pub(crate) fn policy_bounded(maximum_bytes: usize) -> Self {
        let limits = crate::encoding::PackagePolicyRecoveryLimits::default();
        Self {
            policy_elements: Some(limits.maximum_sequence_elements),
            maximum_policy_depth: limits.maximum_depth,
            ..Self::bounded(maximum_bytes.min(limits.maximum_bytes))
        }
    }

    pub(crate) fn policy_bytes<T>(
        magic: &[u8],
        row: &T,
        policy: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<Vec<u8>, PackageReviewEncodingError> {
        let mut encoder = Self::policy_bounded(4 * 1024 * 1024);
        let _ = encoder.output.try_reserve(256);
        encoder.fixed_bytes(magic);
        encoder.u16(crate::encoding::PACKAGE_POLICY_BASELINE_VERSION);
        policy(&mut encoder, row)?;
        encoder.finish()
    }

    #[cfg(any(test, feature = "full-policy-recovery"))]
    pub(super) fn policy_preallocated(
        expected_length: usize,
    ) -> Result<Self, PackageReviewEncodingError> {
        let mut encoder = Self::policy_bounded(expected_length);
        if expected_length > encoder.maximum_bytes {
            return Err(PackageReviewEncodingError::new(
                "package policy verification exceeds its byte ceiling",
            ));
        }
        encoder
            .output
            .try_reserve_exact(expected_length)
            .map_err(|_| {
                PackageReviewEncodingError::new("package policy verification allocation failed")
            })?;
        Ok(encoder)
    }

    pub(crate) fn nested<T>(
        &mut self,
        encode: impl FnOnce(&mut Self) -> Result<T, PackageReviewEncodingError>,
    ) -> Result<T, PackageReviewEncodingError> {
        if self.policy_elements.is_none() {
            return encode(self);
        }
        self.policy_elements(1)?;
        if self.policy_depth >= self.maximum_policy_depth {
            return Err(PackageReviewEncodingError::new(
                "package policy exceeds its nesting ceiling",
            ));
        }
        self.policy_depth += 1;
        let result = encode(self);
        self.policy_depth -= 1;
        result
    }

    fn policy_elements(&mut self, count: usize) -> Result<(), PackageReviewEncodingError> {
        if let Some(remaining) = self.policy_elements {
            self.policy_elements = Some(remaining.checked_sub(count).ok_or_else(|| {
                PackageReviewEncodingError::new(
                    "package policy exceeds its aggregate element ceiling",
                )
            })?);
        }
        Ok(())
    }

    pub(crate) fn finish(self) -> Result<Vec<u8>, PackageReviewEncodingError> {
        if self.text.is_some() {
            return Err(PackageReviewEncodingError::new(
                "text encoder requires text completion",
            ));
        }
        if self.exceeded {
            Err(PackageReviewEncodingError::new(
                "package review exceeds its canonical encoding byte ceiling",
            ))
        } else {
            Ok(self.output)
        }
    }

    pub(crate) fn append(&mut self, bytes: &[u8]) {
        if self.exceeded {
            return;
        }
        let Some(required) = self.encoded_bytes.checked_add(bytes.len()) else {
            self.exceeded = true;
            return;
        };
        if required > self.maximum_bytes {
            self.exceeded = true;
            return;
        }
        self.encoded_bytes = required;
        if !self.write_binary {
            return;
        }
        if self.output.capacity() - self.output.len() < bytes.len()
            && self.output.try_reserve(bytes.len()).is_err()
        {
            self.exceeded = true;
            return;
        }
        self.output.extend_from_slice(bytes);
    }

    pub(crate) fn append_length_prefixed(&mut self, count: u64, bytes: &[u8]) {
        if self.exceeded {
            return;
        }
        let Some(total) = bytes.len().checked_add(8) else {
            self.exceeded = true;
            return;
        };
        let Some(required) = self.encoded_bytes.checked_add(total) else {
            self.exceeded = true;
            return;
        };
        if required > self.maximum_bytes {
            self.exceeded = true;
            return;
        }
        self.encoded_bytes = required;
        if !self.write_binary {
            return;
        }
        if self.output.capacity() - self.output.len() < total
            && self.output.try_reserve(total).is_err()
        {
            self.exceeded = true;
            return;
        }
        self.output.extend_from_slice(&count.to_le_bytes());
        self.output.extend_from_slice(bytes);
    }

    pub(crate) fn sequence<T>(
        &mut self,
        values: &[T],
        encode_value: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<(), PackageReviewEncodingError> {
        self.sequence_by_index(values.len(), |encoder, index| {
            encode_value(encoder, &values[index])
        })
    }

    pub(crate) fn sequence_by_index(
        &mut self,
        length: usize,
        encode_value: impl Fn(&mut Self, usize) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<(), PackageReviewEncodingError> {
        self.policy_elements(length)?;
        let count = u64::try_from(length).map_err(|_| {
            PackageReviewEncodingError::new("package policy sequence count overflows")
        })?;
        self.append(&count.to_le_bytes());
        if let Some(text) = &mut self.text {
            text.sequence(count);
            for index in 0..length {
                if let Some(text) = &mut self.text {
                    text.item();
                }
                let result = encode_value(self, index);
                if let Some(text) = &mut self.text {
                    text.end();
                }
                result?;
            }
            if let Some(text) = &mut self.text {
                text.end();
            }
        } else {
            for index in 0..length {
                encode_value(self, index)?;
            }
        }
        self.check()
    }

    pub(crate) fn option<T: ?Sized>(
        &mut self,
        value: Option<&T>,
        encode_value: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<(), PackageReviewEncodingError> {
        self.append(&[u8::from(value.is_some())]);
        if let Some(text) = &mut self.text {
            text.option(value.is_some());
        }
        match value {
            None => {}
            Some(value) => {
                let result = encode_value(self, value);
                if let Some(text) = &mut self.text {
                    text.end();
                }
                result?;
            }
        }
        self.check()
    }

    pub(crate) fn field_by<T, R: FieldPayload>(
        &mut self,
        name: &'static str,
        value: T,
        encode: impl FnOnce(&mut Self, T) -> R,
    ) -> Result<(), PackageReviewEncodingError> {
        self.field(name, |encoder| encode(encoder, value).field_payload())
    }

    pub(crate) fn option_field<T: ?Sized>(
        &mut self,
        name: &'static str,
        value: Option<&T>,
        encode_value: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<(), PackageReviewEncodingError> {
        self.field(name, |encoder| encoder.option(value, encode_value))
    }

    pub(crate) fn sequence_field<T>(
        &mut self,
        name: &'static str,
        values: &[T],
        encode_value: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<(), PackageReviewEncodingError> {
        self.field(name, |encoder| encoder.sequence(values, encode_value))
    }

    pub(crate) fn package_identity(&mut self, identity: PackageKeyIdentity) {
        if let Some(observer) = &mut self.membership {
            let result = observer.package(identity);
            self.record_membership_result(result);
        }
        self.fixed_bytes(&identity.digest());
    }

    pub(crate) fn optional_package_identity(&mut self, identity: Option<PackageKeyIdentity>) {
        let _ = self.option(identity.as_ref(), |encoder, identity| {
            encoder.package_identity(*identity);
            Ok(())
        });
    }

    pub(crate) fn check(&self) -> Result<(), PackageReviewEncodingError> {
        if self.membership_error.is_some() {
            return Err(PackageReviewEncodingError::new(
                "package policy membership validation failed",
            ));
        }
        if let Some(text) = &self.text {
            text.check()?;
        }
        if self.exceeded {
            Err(PackageReviewEncodingError::new(
                "package review exceeds its canonical encoding byte ceiling",
            ))
        } else {
            Ok(())
        }
    }
}

pub(crate) trait FieldPayload {
    fn field_payload(self) -> Result<(), PackageReviewEncodingError>;
}

impl FieldPayload for () {
    fn field_payload(self) -> Result<(), PackageReviewEncodingError> {
        Ok(())
    }
}

impl FieldPayload for Result<(), PackageReviewEncodingError> {
    fn field_payload(self) -> Result<(), PackageReviewEncodingError> {
        self
    }
}

macro_rules! encode_canonical_component {
    ($magic:expr, $policy:expr $(,)?) => {
        pub fn canonical_bytes(
            &self,
        ) -> Result<Vec<u8>, crate::encoding::PackageReviewEncodingError> {
            crate::encoding::encode::encoder::Encoder::policy_bytes($magic, self, $policy)
        }
    };
}
pub(crate) use encode_canonical_component;
