// Bounded recovery of external executable supply policies, callable signatures, and foreign locators.

use super::{
    Error, PackagePolicyRecoveryLimits,
    callable_policy::callable_conformance,
    identity::{nominal, operator_coordinate, package, type_identity},
    public_api::type_parameter,
    reader::Reader,
    signatures::conformance_bound,
};
use crate::encoding::EXTERNAL_SUPPLY_POLICY_MAGIC;
use crate::record::{
    PackagePolicyEvaluatedBindingProducer, PackagePolicyExternalBinding,
    PackagePolicyExternalCallableSignature, PackagePolicyExternalExecutableSupply,
    PackagePolicyExternalRequirement, PackageReviewExternalCallableParameter,
    PackageReviewForeignLocator,
};

impl PackagePolicyExternalExecutableSupply {
    super::recover_canonical_component!(EXTERNAL_SUPPLY_POLICY_MAGIC, policy,);
}

pub(in crate::encoding::recovery) fn policy(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyExternalExecutableSupply, Error> {
    Ok(PackagePolicyExternalExecutableSupply {
        callable: nominal(reader)?,
        target_context: super::identity::target_context(reader)?,
        signature: external_signature(reader)?,
        requirement: requirement(reader)?,
        binding: binding(reader)?,
    })
}

pub(in crate::encoding::recovery) fn external_signature(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyExternalCallableSignature, Error> {
    Ok(PackagePolicyExternalCallableSignature {
        lifetime_parameter_count: reader.usize()?,
        static_parameters: reader.sequence(3, type_parameter)?,
        conformance_bounds: reader.sequence(1, conformance_bound)?,
        parameters: reader.sequence(10, |reader| {
            Ok(PackageReviewExternalCallableParameter {
                type_identity: type_identity(reader)?,
                is_const: reader.boolean()?,
                is_mutable: reader.boolean()?,
            })
        })?,
        return_type: reader.option(type_identity)?,
    })
}

pub(in crate::encoding::recovery) fn requirement(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyExternalRequirement, Error> {
    Ok(super::tag!(reader => {
        0 => PackagePolicyExternalRequirement::Trait(callable_conformance(reader)?),
        1 => PackagePolicyExternalRequirement::Operator {
            coordinate: operator_coordinate(reader)?,
            alias: reader.option(Reader::string)?,
        },
        2 => PackagePolicyExternalRequirement::TopLevelRequirement {
            identity: nominal(reader)?,
            signature: external_signature(reader)?,
            alias: reader.option(Reader::string)?,
        },
    }))
}

// @Volatile: tags 2, 3, and 4 are retired external binding encodings and must keep rejecting with `InvalidTag`.
pub(in crate::encoding::recovery) fn binding(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyExternalBinding, Error> {
    Ok(super::tag!(reader => {
        0 => PackagePolicyExternalBinding::Syscall {
            number: reader.i64()?,
        },
        1 => PackagePolicyExternalBinding::CompilerIntrinsic,
        5 => PackagePolicyExternalBinding::NormalizedImport {
            target: target(reader)?,
            locator: locator(reader)?,
            producer: producer(reader)?,
        },
        6 => PackagePolicyExternalBinding::NormalizedSyscall {
            target: target(reader)?,
            number: reader.i64()?,
            producer: producer(reader)?,
        },
    }))
}

pub(in crate::encoding::recovery) fn target(reader: &mut Reader<'_>) -> Result<String, Error> {
    reader.validated_string(|name| {
        if target::TargetProfile::ALL
            .iter()
            .any(|profile| profile.identity().as_str() == name)
        {
            Ok(())
        } else {
            Err(Error::InvalidValue)
        }
    })
}

pub(in crate::encoding::recovery) fn producer(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyEvaluatedBindingProducer, Error> {
    Ok(PackagePolicyEvaluatedBindingProducer {
        declaration: nominal(reader)?,
        package: reader.option(package)?,
        callable_identity: reader.string()?,
    })
}

pub(in crate::encoding::recovery) fn locator(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewForeignLocator, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewForeignLocator::PeByName {
            library: reader.bytes()?,
            export: reader.bytes()?,
        },
        1 => PackageReviewForeignLocator::PeByOrdinal {
            library: reader.bytes()?,
            ordinal: reader.u16()?,
        },
        2 => PackageReviewForeignLocator::ElfVersioned {
            object: reader.bytes()?,
            symbol: reader.bytes()?,
            version: reader.bytes()?,
        },
        3 => PackageReviewForeignLocator::MachODylibSymbol {
            install_name: reader.bytes()?,
            symbol: reader.bytes()?,
        },
        4 => PackageReviewForeignLocator::WasmImport {
            module: reader.bytes()?,
            name: reader.bytes()?,
        },
    }))
}

#[cfg(test)]
mod codec_tests {
    use super::*;
    use crate::record::{
        PackageReviewNominalIdentity, PackageReviewNominalOwner,
        PackageReviewToolchainSourceIdentity, PackageReviewTypeIdentity,
    };

    #[test]
    fn explicit_parameter_flags_round_trip_and_old_schema_rejects() {
        let identity = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::ToolchainSource(
                PackageReviewToolchainSourceIdentity { digest: [1; 32] },
            ),
            path: "sample::operation".into(),
        };
        for (is_const, is_mutable) in [(false, false), (true, false), (false, true)] {
            let signature = PackagePolicyExternalCallableSignature {
                lifetime_parameter_count: 1,
                static_parameters: Vec::new(),
                conformance_bounds: Vec::new(),
                parameters: vec![PackageReviewExternalCallableParameter {
                    type_identity: PackageReviewTypeIdentity {
                        canonical: "u32".into(),
                    },
                    is_const,
                    is_mutable,
                }],
                return_type: None,
            };
            let supply = PackagePolicyExternalExecutableSupply {
                callable: identity.clone(),
                target_context: crate::record::PackagePolicyTargetContext::TargetIndependent,
                signature: signature.clone(),
                requirement: PackagePolicyExternalRequirement::TopLevelRequirement {
                    identity: identity.clone(),
                    signature,
                    alias: None,
                },
                binding: PackagePolicyExternalBinding::CompilerIntrinsic,
            };
            let bytes = supply.canonical_bytes().expect("encode inert policy");
            let recovered = PackagePolicyExternalExecutableSupply::recover_canonical(
                &bytes,
                PackagePolicyRecoveryLimits::default(),
            )
            .expect("recover current parameter encoding");
            assert_eq!(recovered, supply);

            let mut old_version = bytes;
            let offset = EXTERNAL_SUPPLY_POLICY_MAGIC.len();
            old_version[offset..offset + 2].copy_from_slice(
                &(crate::encoding::PACKAGE_POLICY_BASELINE_VERSION - 1).to_le_bytes(),
            );
            assert!(matches!(
                PackagePolicyExternalExecutableSupply::recover_canonical(
                    &old_version,
                    PackagePolicyRecoveryLimits::default(),
                ),
                Err(Error::UnsupportedVersion),
            ));
        }
    }

    #[test]
    fn retired_external_binding_tags_reject_with_invalid_tag() {
        for tag in [2u8, 3u8, 4u8, 7u8] {
            let bytes = [tag];
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(binding(&mut reader), Err(Error::InvalidTag));
        }
    }
}
