// Bounded binary, text, and membership-observer encoder for package-review evidence and policy components.

use super::PackageReviewEncodingError;
use semantic_vocabulary::PackageKeyIdentity;

mod membership;
mod policy_rows;
mod scalars;
pub(in crate::encoding) mod text;

pub(crate) struct Encoder<'text> {
    pub(in crate::encoding) applied_services: bool,
    pub(in crate::encoding) encoded_applied_service: bool,
    pub(in crate::encoding) applied_providers: bool,
    pub(in crate::encoding) encoded_applied_provider: bool,
    output: Vec<u8>,
    text: Option<text::Writer<'text>>,
    membership: Option<&'text mut dyn super::membership::Observer>,
    membership_error: Option<crate::encoding::PackagePolicyMembershipError>,
    encoded_bytes: usize,
    maximum_bytes: usize,
    exceeded: bool,
    measure_only: bool,
    retain_binary_with_text: bool,
    policy_elements: Option<usize>,
    policy_depth: usize,
    maximum_policy_depth: usize,
}

impl<'text> Encoder<'text> {
    pub(crate) fn bounded(maximum_bytes: usize) -> Self {
        Self {
            applied_services: true,
            encoded_applied_service: false,
            applied_providers: true,
            encoded_applied_provider: false,
            output: Vec::new(),
            text: None,
            membership: None,
            membership_error: None,
            encoded_bytes: 0,
            maximum_bytes,
            exceeded: false,
            measure_only: false,
            retain_binary_with_text: false,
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
        version: u16,
        row: &T,
        policy: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<Vec<u8>, PackageReviewEncodingError> {
        Self::versioned_policy_bytes(magic, version, version, row, policy)
    }

    /// Select the oldest exact format for the contents in the same encoder pass.
    pub(crate) fn versioned_policy_bytes<T>(
        magic: &[u8],
        nominal_version: u16,
        applied_version: u16,
        row: &T,
        policy: impl Fn(&mut Self, &T) -> Result<(), PackageReviewEncodingError>,
    ) -> Result<Vec<u8>, PackageReviewEncodingError> {
        let mut encoder = Self::policy_bounded(4 * 1024 * 1024);
        encoder.fixed_bytes(magic);
        encoder.u16(nominal_version);
        policy(&mut encoder, row)?;
        let has_applied_service = encoder.encoded_applied_service;
        let mut bytes = encoder.finish()?;
        if has_applied_service {
            bytes[magic.len()..magic.len() + 2].copy_from_slice(&applied_version.to_le_bytes());
        }
        Ok(bytes)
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
        if self.measure_only
            || (self.text.is_some() && !self.retain_binary_with_text)
            || self.membership.is_some()
        {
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
        if self.measure_only
            || (self.text.is_some() && !self.retain_binary_with_text)
            || self.membership.is_some()
        {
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
    ($magic:expr, $version:expr, $policy:expr $(,)?) => {
        pub fn canonical_bytes(
            &self,
        ) -> Result<Vec<u8>, crate::encoding::PackageReviewEncodingError> {
            crate::encoding::encode::encoder::Encoder::policy_bytes($magic, $version, self, $policy)
        }
    };
}
pub(crate) use encode_canonical_component;
