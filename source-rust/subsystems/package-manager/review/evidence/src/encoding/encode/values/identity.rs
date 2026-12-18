// Support module encoding nominal identities, applied service/provider receivers, selection owners, callable supplies, and target contexts.

use super::super::encoder::Encoder;
use crate::encoding::PackageReviewEncodingError;
use crate::record::{
    PackageReviewCallableSupply, PackageReviewNominalIdentity, PackageReviewNominalOwner,
};

pub(crate) fn encode_nominal(
    encoder: &mut Encoder,
    identity: &PackageReviewNominalIdentity,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("owner", |encoder| {
        match identity.owner {
            PackageReviewNominalOwner::Package(package) => {
                encoder.tag("package", 0);
                encoder.package_identity_field("package", package)?;
            }
            PackageReviewNominalOwner::ToolchainSource(source) => {
                encoder.tag("toolchain_source", 1);
                encoder.fixed_bytes_field("source_digest", &source.digest())?;
            }
            PackageReviewNominalOwner::Unresolved => {
                return Err(PackageReviewEncodingError::new(
                    "package review cannot encode unresolved nominal ownership",
                ));
            }
        };
        Ok(())
    })?;
    encoder.observe_nominal_path(&identity.path)?;
    encoder.field("path", |encoder| encoder.string(&identity.path))
}

/// Plain services use the nominal encoding (owner tags 0 and 1). Tag 2
/// introduces an applied service and frames its original declaration separately.
pub(crate) fn encode_service(
    encoder: &mut Encoder,
    service: &crate::record::PackageReviewServiceIdentity,
) -> Result<(), PackageReviewEncodingError> {
    encode_service_receiver(encoder, &service.declaration, service.application.as_ref())
}

pub(crate) fn encode_service_receiver(
    encoder: &mut Encoder,
    declaration: &PackageReviewNominalIdentity,
    application: Option<&crate::record::PackageReviewTypeIdentity>,
) -> Result<(), PackageReviewEncodingError> {
    if let Some(application) = application {
        encoder.observe_service_application(&application.canonical)?;
        encoder.tag("applied_service", 2);
        encoder.field_by("declaration", declaration, encode_nominal)?;
        encoder.string_field("application", &application.canonical)
    } else {
        encode_nominal(encoder, declaration)
    }
}

/// Plain providers keep the nominal encoding (owner tags 0 and 1). Tag 2 frames
/// an applied provider declaration alongside its complete static arguments.
pub(crate) fn encode_provider_receiver(
    encoder: &mut Encoder,
    declaration: &PackageReviewNominalIdentity,
    application: Option<&crate::record::PackageReviewTypeIdentity>,
) -> Result<(), PackageReviewEncodingError> {
    if let Some(application) = application {
        encoder.observe_static_argument(&application.canonical)?;
        encoder.tag("applied_provider", 2);
        encoder.field_by("declaration", declaration, encode_nominal)?;
        encoder.string_field("application", &application.canonical)
    } else {
        encode_nominal(encoder, declaration)
    }
}

// Shared by calling-opaque and representation policies: identical owner wire tags, differing only in the unresolved-ownership error label.
pub(in crate::encoding) fn encode_selection_owner(
    encoder: &mut Encoder,
    owner: &PackageReviewNominalOwner,
    unresolved_context: &'static str,
) -> Result<(), PackageReviewEncodingError> {
    match owner {
        PackageReviewNominalOwner::Package(package) => {
            encoder.tag("package", 0);
            encoder.package_identity_field("package", *package)?;
        }
        PackageReviewNominalOwner::ToolchainSource(source) => {
            encoder.tag("toolchain_source", 1);
            encoder.fixed_bytes_field("digest", &source.digest())?;
        }
        PackageReviewNominalOwner::Unresolved => {
            return Err(PackageReviewEncodingError::new(unresolved_context));
        }
    };
    Ok(())
}

pub(crate) fn encode_supply(
    encoder: &mut Encoder,
    supply: PackageReviewCallableSupply,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("supply", |encoder| {
        match supply {
            PackageReviewCallableSupply::CheckedBody => encoder.tag("checked_body", 0),
            PackageReviewCallableSupply::Requirement => encoder.tag("requirement", 1),
            PackageReviewCallableSupply::Boundary => encoder.tag("boundary", 2),
            PackageReviewCallableSupply::AdmissionClaim => encoder.tag("admission_claim", 3),
            PackageReviewCallableSupply::ExternalRealization => {
                encoder.tag("external_realization", 4)
            }
            PackageReviewCallableSupply::TopLevelRequirement => {
                encoder.tag("top_level_requirement", 5)
            }
        };
        Ok(())
    })?;
    Ok(())
}

// Target context records authored scope as inert disclosure, independent of selected-provider authority.
pub(in crate::encoding::encode) fn encode_target_context(
    encoder: &mut Encoder,
    context: &crate::record::PackagePolicyTargetContext,
) -> Result<(), PackageReviewEncodingError> {
    context
        .validate_canonical_structure()
        .map_err(PackageReviewEncodingError::new)?;
    match context {
        crate::record::PackagePolicyTargetContext::TargetIndependent => {
            encoder.tag("target_independent", 0);
        }
        crate::record::PackagePolicyTargetContext::TargetMember { target } => {
            encoder.tag("target_member", 1);
            encoder.field("target", |encoder| encoder.string(target))?;
        }
    }
    Ok(())
}
