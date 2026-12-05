// Typed recovery of normalized policy without reconstructing compiler authority.
// `external` owns the component envelope while `reader` accounts for hostile framing and allocations; leaf decoders mirror stable signature, contract, expression, identity, and behavior vocabulary without inspecting compiler representations or reconstructing proofs.
// `recover_component` and `recover_canonical_component!` keep component framing, structural validation, and canonical round-trip scratch charges on one shared decoder budget, and `tag!` dispatches byte tags with a trailing invalid-tag rejection.

pub(in crate::encoding::recovery) mod calling;
pub(in crate::encoding::recovery) mod clauses;
pub(in crate::encoding::recovery) mod components;
pub(in crate::encoding::recovery) mod framing;

pub(in crate::encoding::recovery) use calling::{
    callable_policy, calling_application, intrinsic, physical_calling_policy,
};
pub(in crate::encoding::recovery) use clauses::{
    behavior, contracts, declarations, expressions, signatures, structural_expressions,
};
pub(in crate::encoding::recovery) use components::{
    conformance, external, public_api, representation, selected_providers,
};
pub(in crate::encoding::recovery) use framing::{identity, policy_recovery_accounting, reader};

use super::PackagePolicyRecoveryLimits;
use PackagePolicyRecoveryError as Error;
pub(crate) use policy_recovery_accounting::{
    PackagePolicyRecoveryError, PackagePolicyRecoveryUsage,
};

fn recover_component<Policy>(
    bytes: &[u8],
    limits: PackagePolicyRecoveryLimits,
    magic: &[u8],
    supports_version: impl FnOnce(u16) -> bool,
    decode: impl FnOnce(&mut reader::Reader<'_>, u16) -> Result<Policy, Error>,
    validate: impl FnOnce(&Policy) -> Result<(), Error>,
    encode: impl FnOnce(&Policy) -> Result<Vec<u8>, crate::encoding::PackageReviewEncodingError>,
) -> Result<Policy, Error> {
    let mut reader = reader::Reader::new(bytes, limits)?;
    reader.literal(magic)?;
    let version = reader.u16()?;
    if !supports_version(version) {
        return Err(Error::UnsupportedVersion);
    }
    let policy = decode(&mut reader, version)?;
    reader.finish()?;
    validate(&policy)?;
    reader.canonical_scratch(bytes.len())?;
    if encode(&policy).map_err(|_| Error::NonCanonicalEncoding)? != bytes {
        return Err(Error::NonCanonicalEncoding);
    }
    Ok(policy)
}

macro_rules! recover_canonical_component {
    ($magic:expr, $version:expr, $decode:expr, validate $(, also $earlier:expr)* $(,)?) => {
        pub fn recover_canonical(
            bytes: &[u8],
            limits: PackagePolicyRecoveryLimits,
        ) -> Result<Self, Error> {
            crate::encoding::recovery::policy::recover_component(
                bytes,
                limits,
                $magic,
                |version| version == $version $(|| version == $earlier)*,
                |reader, _| $decode(reader),
                |policy| {
                    policy
                        .validate_canonical_structure()
                        .map_err(|_| Error::InvalidValue)
                },
                Self::canonical_bytes,
            )
        }
    };
    ($magic:expr, $version:expr, $decode:expr $(,)?) => {
        pub fn recover_canonical(
            bytes: &[u8],
            limits: PackagePolicyRecoveryLimits,
        ) -> Result<Self, Error> {
            crate::encoding::recovery::policy::recover_component(
                bytes,
                limits,
                $magic,
                |version| version == $version,
                |reader, _| $decode(reader),
                |_| Ok(()),
                Self::canonical_bytes,
            )
        }
    };
}
pub(crate) use recover_canonical_component;

macro_rules! tag {
    ($reader:expr => { $($tag:literal => $variant:expr),+ $(,)? }) => {
        match $reader.byte()? {
            $($tag => $variant,)+
            _ => return Err(Error::InvalidTag),
        }
    };
}

pub(crate) use tag;

#[cfg(test)]
mod integer_aggregate_format_tests {
    use super::{Error, PackagePolicyRecoveryLimits};
    use crate::encoding::{
        CALLING_POLICY_MAGIC, PACKAGE_POLICY_BASELINE_MAGIC, REPRESENTATION_POLICY_MAGIC,
        SELECTED_PROVIDER_POLICY_MAGIC, TERMINAL_PERMISSION_POLICY_MAGIC,
    };
    use crate::record::{
        PackagePolicyBaseline, PackagePolicyCallingPlan, PackagePolicyRepresentation,
        PackagePolicySelectedProviders, PackagePolicyTerminalPermissions,
    };

    #[test]
    fn physical_calling_components_reject_headers_that_erase_integer_aggregate_class() {
        type Recover = fn(&[u8], PackagePolicyRecoveryLimits) -> Result<(), Error>;
        // These are the actual predecessor formats, not VERSION - 1: forgetting
        // to bump any enclosing component must fail before its body is read.
        let previous: &[(&[u8], u16, Recover)] = &[
            (PACKAGE_POLICY_BASELINE_MAGIC, 33, |bytes, limits| {
                PackagePolicyBaseline::recover_canonical(bytes, limits).map(|_| ())
            }),
            (CALLING_POLICY_MAGIC, 16, |bytes, limits| {
                PackagePolicyCallingPlan::recover_canonical(bytes, limits).map(|_| ())
            }),
            (REPRESENTATION_POLICY_MAGIC, 14, |bytes, limits| {
                PackagePolicyRepresentation::recover_canonical(bytes, limits).map(|_| ())
            }),
            (SELECTED_PROVIDER_POLICY_MAGIC, 24, |bytes, limits| {
                PackagePolicySelectedProviders::recover_canonical(bytes, limits).map(|_| ())
            }),
            (TERMINAL_PERMISSION_POLICY_MAGIC, 13, |bytes, limits| {
                PackagePolicyTerminalPermissions::recover_canonical(bytes, limits).map(|_| ())
            }),
        ];
        for (magic, version, recover) in previous {
            let mut bytes = magic.to_vec();
            bytes.extend_from_slice(&version.to_le_bytes());
            assert_eq!(
                recover(&bytes, PackagePolicyRecoveryLimits::default()),
                Err(Error::UnsupportedVersion)
            );
        }
    }
}
