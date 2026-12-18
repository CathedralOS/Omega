// Receipt-free policy-row projection and standalone row/key encoders under a
// shared sizing and emission budget.
//
// We project a `PackagePolicyBaseline` (or standalone terminal permissions and
// runtime permission sets) into a sorted, duplicate-free `Vec<PackagePolicyRow>`:
// `assembly` counts the exact row total up front, `builder::Builder` charges
// the row-table memory against `PackagePolicyRowLimits` and preallocates it,
// and each pushed row runs a two-pass `Encoder::row_measure` -> `row_output`
// cycle so key bytes, canonical binary, and canonical text are reserved to
// exact lengths before allocation. Public API declarations are projected by
// `declarations`, and terminal/representation components by `components`.

// Scope boundary: this module only projects and frames canonical rows and
// standalone keys (`domain_issuance_row_key`, restricted build request text).
// Comparing baseline vs. candidate row sets and rendering user review documents
// happen in higher `review` layers.

use crate::record::{
    PackagePolicyBaseline, PackagePolicyRow, PackagePolicyRowKind, PackagePolicyRowLimits,
    PackagePolicyRowUsage, PackagePolicyTerminalPermissions,
};
mod assembly;
mod builder;
mod components;
mod declarations;

use super::{PackageReviewEncodingError, baseline, encoder::Encoder};
use builder::Builder;
use semantic_vocabulary::PackageKeyIdentity;

impl PackagePolicyBaseline {
    pub fn canonical_rows_with_limits(
        &self,
        limits: PackagePolicyRowLimits,
    ) -> Result<(Vec<PackagePolicyRow>, PackagePolicyRowUsage), PackageReviewEncodingError> {
        let limits = limits.bounded();
        let count = assembly::count(self)?;
        let mut builder = Builder::new(self.package, self.target, count, limits, false)?;
        assembly::project(&mut builder, self)?;
        builder.finish()
    }
    pub fn acceptance_rows_with_limits(
        &self,
        limits: PackagePolicyRowLimits,
    ) -> Result<(Vec<PackagePolicyRow>, PackagePolicyRowUsage), PackageReviewEncodingError> {
        let count = assembly::acceptance_count(self)?;
        let mut builder = Builder::new(self.package, self.target, count, limits.bounded(), true)?;
        assembly::project(&mut builder, self)?;
        builder.finish()
    }
}

impl PackagePolicyTerminalPermissions {
    pub fn acceptance_rows_with_limits(
        &self,
        limits: PackagePolicyRowLimits,
    ) -> Result<(Vec<PackagePolicyRow>, PackagePolicyRowUsage), PackageReviewEncodingError> {
        let count = self.services.iter().try_fold(0usize, |count, service| {
            count
                .checked_add(service.permissions.len())
                .ok_or_else(|| rejected("terminal permission row count overflows"))
        })?;
        let mut builder = Builder::new(self.package, self.target, count, limits.bounded(), true)?;
        components::terminal(&mut builder, self)?;
        builder.finish()
    }
}

pub(crate) fn runtime_permission_rows(
    package: PackageKeyIdentity,
    target: target::TargetProfile,
    permissions: &[crate::permission_acceptance::RuntimeServicePermission],
    assumptions: &[crate::record::PackagePolicyComponentAssumption],
) -> Result<Vec<PackagePolicyRow>, PackageReviewEncodingError> {
    let mut builder = Builder::new(
        package,
        target,
        permissions.len().saturating_add(assumptions.len()),
        PackagePolicyRowLimits::default(),
        true,
    )?;
    for row in permissions {
        components::terminal_permission(&mut builder, &row.service, &row.permission)?;
    }
    assembly::component_assumptions_rows(&mut builder, assumptions)?;
    builder.finish().map(|(rows, _)| rows)
}

pub fn restricted_build_request_acceptance_text(
    package: PackageKeyIdentity,
    target: target::TargetProfile,
    request: &build_consent::RestrictedBuildRequest,
) -> Result<String, PackageReviewEncodingError> {
    let request = crate::record::PackagePolicyRestrictedBuildRequest::from(request);
    canonical_request_text(|encoder| {
        builder::frame_row(
            encoder,
            package,
            target,
            PackagePolicyRowKind::RestrictedBuildRequest,
            true,
            true,
            &|encoder| baseline::request(encoder, &request),
        )
    })
}

/// Early Build review precedes the declaration of a package identity. Use the
/// same operation payload that the final package row will bind to that owner.
pub fn restricted_build_request_payload(
    request: &build_consent::RestrictedBuildRequest,
) -> Result<String, PackageReviewEncodingError> {
    let request = crate::record::PackagePolicyRestrictedBuildRequest::from(request);
    canonical_request_text(|encoder| baseline::request(encoder, &request))
}

fn canonical_request_text(
    frame: impl Fn(&mut Encoder) -> Result<(), PackageReviewEncodingError>,
) -> Result<String, PackageReviewEncodingError> {
    let limits = PackagePolicyRowLimits::default();
    let mut measure = Encoder::row_measure(
        limits.maximum_canonical_bytes,
        Some(limits.maximum_text_bytes),
        limits.maximum_sequence_elements,
        limits.maximum_depth,
    );
    frame(&mut measure)?;
    let (binary_length, text_length, remaining) = measure.row_metrics()?;
    let mut output = Encoder::row_output(
        binary_length,
        Some(text_length),
        remaining,
        limits.maximum_depth,
    )?;
    frame(&mut output)?;
    let (binary, text, _) = output.row_metrics()?;
    if (binary, text) != (binary_length, text_length) {
        return Err(rejected(
            "package policy row sizing disagrees with emission",
        ));
    }
    let (_, canonical_text) = output.finish_row()?;
    Ok(canonical_text)
}

/// Canonical key bytes for a `PackagePolicyRowKind::DomainIssuance` row, matching
/// the exact key emitted during policy-row projection.
pub fn domain_issuance_row_key(
    identity: &crate::record::PackageReviewNominalIdentity,
) -> Result<Vec<u8>, PackageReviewEncodingError> {
    let limits = PackagePolicyRowLimits::default();
    let mut measure = Encoder::row_measure(
        limits.maximum_key_bytes,
        None,
        limits.maximum_sequence_elements,
        limits.maximum_depth,
    );
    super::values::identity::encode_nominal(&mut measure, identity)?;
    let (key_length, _, remaining) = measure.row_metrics()?;
    let mut output = Encoder::row_output(key_length, None, remaining, limits.maximum_depth)?;
    super::values::identity::encode_nominal(&mut output, identity)?;
    let (length, _, _) = output.row_metrics()?;
    if length != key_length {
        return Err(rejected(
            "package policy key sizing disagrees with emission",
        ));
    }
    let (key_bytes, _) = output.finish_row()?;
    Ok(key_bytes)
}

fn rejected(message: &'static str) -> PackageReviewEncodingError {
    PackageReviewEncodingError::new(message)
}
