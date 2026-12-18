// Typed recovery of normalized policy components on one shared decoder budget.
//
// Each component enters through `recover_canonical_component!`, which routes
// into `recover_component`: we construct a bounded `Reader`, verify the exact
// component magic and `PACKAGE_POLICY_BASELINE_VERSION`, decode the payload,
// reject trailing bytes, run optional structural validation, and then charge
// `bytes.len()` of canonical round-trip scratch against the same owned-storage
// budget before re-encoding to confirm exact byte identity. Leaf decoders
// mirror the closed signature, contract, expression, identity, and behavior
// vocabulary, and `tag!` dispatches wire byte tags with a uniform `InvalidTag`
// refusal.

// Scope boundary: this module recovers inert policy records only. It never
// inspects compiler representations, reconstructs proofs, grants admission, or
// migrates obsolete schema versions — any version other than
// `PACKAGE_POLICY_BASELINE_VERSION` is rejected outright.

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
    decode: impl FnOnce(&mut reader::Reader<'_>) -> Result<Policy, Error>,
    validate: impl FnOnce(&Policy) -> Result<(), Error>,
    encode: impl FnOnce(&Policy) -> Result<Vec<u8>, crate::encoding::PackageReviewEncodingError>,
) -> Result<Policy, Error> {
    let mut reader = reader::Reader::new(bytes, limits)?;
    reader.literal(magic)?;
    if reader.u16()? != crate::encoding::PACKAGE_POLICY_BASELINE_VERSION {
        return Err(Error::UnsupportedVersion);
    }
    let policy = decode(&mut reader)?;
    reader.finish()?;
    validate(&policy)?;
    reader.canonical_scratch(bytes.len())?;
    if encode(&policy).map_err(|_| Error::NonCanonicalEncoding)? != bytes {
        return Err(Error::NonCanonicalEncoding);
    }
    Ok(policy)
}

macro_rules! recover_canonical_component {
    ($magic:expr, $decode:expr, validate $(,)?) => {
        pub fn recover_canonical(
            bytes: &[u8],
            limits: PackagePolicyRecoveryLimits,
        ) -> Result<Self, Error> {
            crate::encoding::recovery::policy::recover_component(
                bytes,
                limits,
                $magic,
                $decode,
                |policy| {
                    policy
                        .validate_canonical_structure()
                        .map_err(|_| Error::InvalidValue)
                },
                Self::canonical_bytes,
            )
        }
    };
    ($magic:expr, $decode:expr $(,)?) => {
        pub fn recover_canonical(
            bytes: &[u8],
            limits: PackagePolicyRecoveryLimits,
        ) -> Result<Self, Error> {
            crate::encoding::recovery::policy::recover_component(
                bytes,
                limits,
                $magic,
                $decode,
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
mod schema_version_tests {
    use super::{Error, PackagePolicyRecoveryLimits};
    use crate::encoding::{
        CALLABLE_POLICY_MAGIC, CALLING_POLICY_MAGIC, EXTERNAL_SUPPLY_POLICY_MAGIC,
        PACKAGE_POLICY_BASELINE_MAGIC, PACKAGE_POLICY_BASELINE_VERSION,
        REPRESENTATION_POLICY_MAGIC, SELECTED_PROVIDER_POLICY_MAGIC,
        TERMINAL_PERMISSION_POLICY_MAGIC,
    };
    use crate::record::{
        PackagePolicyBaseline, PackagePolicyCallables, PackagePolicyCallingPlan,
        PackagePolicyExternalExecutableSupply, PackagePolicyRepresentation,
        PackagePolicySelectedProviders, PackagePolicyTerminalPermissions,
    };

    #[test]
    fn every_policy_component_rejects_unknown_schema_versions() {
        type Recover = fn(&[u8], PackagePolicyRecoveryLimits) -> Result<(), Error>;
        let components: &[(&[u8], Recover)] = &[
            (PACKAGE_POLICY_BASELINE_MAGIC, |bytes, limits| {
                PackagePolicyBaseline::recover_canonical(bytes, limits).map(|_| ())
            }),
            (EXTERNAL_SUPPLY_POLICY_MAGIC, |bytes, limits| {
                PackagePolicyExternalExecutableSupply::recover_canonical(bytes, limits).map(|_| ())
            }),
            (CALLING_POLICY_MAGIC, |bytes, limits| {
                PackagePolicyCallingPlan::recover_canonical(bytes, limits).map(|_| ())
            }),
            (REPRESENTATION_POLICY_MAGIC, |bytes, limits| {
                PackagePolicyRepresentation::recover_canonical(bytes, limits).map(|_| ())
            }),
            (SELECTED_PROVIDER_POLICY_MAGIC, |bytes, limits| {
                PackagePolicySelectedProviders::recover_canonical(bytes, limits).map(|_| ())
            }),
            (TERMINAL_PERMISSION_POLICY_MAGIC, |bytes, limits| {
                PackagePolicyTerminalPermissions::recover_canonical(bytes, limits).map(|_| ())
            }),
            (CALLABLE_POLICY_MAGIC, |bytes, limits| {
                PackagePolicyCallables::recover_canonical(bytes, limits).map(|_| ())
            }),
        ];
        for (magic, recover) in components {
            for wrong in
                (0..PACKAGE_POLICY_BASELINE_VERSION).chain([PACKAGE_POLICY_BASELINE_VERSION + 1])
            {
                let mut bytes = magic.to_vec();
                bytes.extend_from_slice(&wrong.to_le_bytes());
                assert_eq!(
                    recover(&bytes, PackagePolicyRecoveryLimits::default()),
                    Err(Error::UnsupportedVersion)
                );
            }
        }
    }
}
