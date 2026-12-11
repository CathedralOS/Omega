// Typed callable recovery under one bounded policy reader.

use crate::encoding::recovery::policy::identity::service;
use crate::record::{
    PackagePolicyCallable, PackagePolicyCallableConformance, PackagePolicyCallableRole,
    PackagePolicyCallables, PackagePolicyServiceReachDependency, PackageReviewCallableSupply,
    PackageReviewCheckedServiceReach, PackageReviewInstallationReach,
    PackageReviewOperatorRealization,
};
pub(in crate::encoding::recovery) mod behavior;
pub(in crate::encoding::recovery) use behavior::{crash_route, termination};

use super::{
    Error, PackagePolicyRecoveryLimits,
    behavior::synchronous_invocation,
    contracts::callable_contract,
    declarations::operator_spelling,
    identity::{nominal, operator_coordinate, package, signature_parameter, type_identity},
    public_api::type_parameter,
    reader::Reader,
    signatures::conformance_bound,
};
use crate::encoding::{CALLABLE_POLICY_MAGIC, PACKAGE_CALLABLE_POLICY_VERSION};

impl PackagePolicyCallables {
    pub fn recover_canonical(
        bytes: &[u8],
        limits: PackagePolicyRecoveryLimits,
    ) -> Result<Self, Error> {
        super::recover_component(
            bytes,
            limits,
            CALLABLE_POLICY_MAGIC,
            |version| {
                (crate::encoding::CALLABLE_POLICY_WITH_NOMINAL_SERVICES
                    ..=PACKAGE_CALLABLE_POLICY_VERSION)
                    .contains(&version)
            },
            |reader, version| {
                policy(
                    reader,
                    version >= crate::encoding::CALLABLE_POLICY_WITH_REACH_MEMBERS,
                )
            },
            |policy| {
                policy
                    .validate_canonical_structure()
                    .map_err(|_| Error::InvalidValue)
            },
            Self::canonical_bytes,
        )
    }
}

pub(in crate::encoding::recovery) fn policy(
    reader: &mut Reader<'_>,
    with_members: bool,
) -> Result<PackagePolicyCallables, Error> {
    Ok(PackagePolicyCallables {
        package: package(reader)?,
        target: super::selected_providers::target(reader)?,
        callables: reader.sequence(1, |reader| callable(reader, with_members))?,
    })
}

pub(in crate::encoding::recovery) fn callable(
    reader: &mut Reader<'_>,
    with_members: bool,
) -> Result<PackagePolicyCallable, Error> {
    Ok(PackagePolicyCallable {
        role: super::tag!(reader => {
            0 => PackagePolicyCallableRole::Boundary,
            1 => PackagePolicyCallableRole::Public,
            2 => PackagePolicyCallableRole::Build,
            3 => PackagePolicyCallableRole::PrivateAssumption,
            4 => PackagePolicyCallableRole::PrivateExternal,
            5 => PackagePolicyCallableRole::PrivateChecked,
        }),
        identity: nominal(reader)?,
        target_context: super::identity::target_context(reader)?,
        supply: supply(reader)?,
        spelling: reader.option(operator_spelling)?,
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        conformance_bounds: reader.sequence(1, conformance_bound)?,
        parameters: reader.sequence(18, signature_parameter)?,
        native_callback_parameters: reader.sequence(6, |reader| {
            Ok(crate::record::PackageReviewNativeCallbackParameter {
                name: reader.string()?,
                binder: reader.string()?,
                native_ordinal: reader.u32()?,
            })
        })?,
        return_type: reader.option(type_identity)?,
        conformances: reader.sequence(1, callable_conformance)?,
        operator_realizations: reader.sequence(1, |reader| {
            Ok(PackageReviewOperatorRealization {
                coordinate: operator_coordinate(reader)?,
                alias: reader.option(|reader| reader.string())?,
            })
        })?,
        requirement_realizations: reader.sequence(1, |reader| {
            Ok(crate::record::PackageReviewRequirementRealization {
                requirement_identity: nominal(reader)?,
                alias: reader.option(|reader| reader.string())?,
            })
        })?,
        contracts: reader.sequence(4, callable_contract)?,
        declared_service_reach: reader.option(|reader| reader.sequence(41, service))?,
        service_reach_dependency: PackagePolicyServiceReachDependency {
            concrete: reader.sequence(41, service)?,
            parameters: reader.sequence(4, |reader| reader.u32())?,
            members: if with_members {
                reader.sequence(102, |reader| {
                    Ok(crate::record::PackagePolicyReachMember {
                        parameter: reader.u32()?,
                        declaring_trait: nominal(reader)?,
                        trait_application: type_identity(reader)?,
                        requirement: nominal(reader)?,
                        arguments: reader.sequence(8, type_identity)?,
                    })
                })?
            } else {
                Vec::new()
            },
        },
        checked_service_reach: super::tag!(reader => {
            0 => PackageReviewCheckedServiceReach::NoCheckedBody,
            1 => PackageReviewCheckedServiceReach::CheckedBody {
                realized: reader.sequence(41, service)?,
                concrete: reader.sequence(41, service)?,
            },
        }),
        unresolved_installation_reaches: reader.sequence(49, |reader| {
            Ok(PackageReviewInstallationReach {
                requirement: nominal(reader)?,
                upper_bound: reader.sequence(41, service)?,
            })
        })?,
        declared_synchronous_invocations: reader
            .option(|reader| reader.sequence(1, synchronous_invocation))?,
        realized_synchronous_invocations: reader.sequence(1, synchronous_invocation)?,
        capability_flows: reader.sequence(42, behavior::capability)?,
        reachable_capability_flows: reader.sequence(42, behavior::capability)?,
        declared_may_suspend: reader.option(|reader| reader.boolean())?,
        declared_may_block: reader.option(|reader| reader.boolean())?,
        declared_termination: reader.option(behavior::termination)?,
        checked_may_suspend: reader.boolean()?,
        checked_may_block: reader.boolean()?,
        checked_termination: behavior::termination(reader)?,
        checked_crash: behavior::crash(reader)?,
        mutation: behavior::mutation(reader)?,
    })
}

pub(in crate::encoding::recovery) fn supply(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewCallableSupply, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewCallableSupply::CheckedBody,
        1 => PackageReviewCallableSupply::Requirement,
        2 => PackageReviewCallableSupply::Boundary,
        3 => PackageReviewCallableSupply::AdmissionClaim,
        4 => PackageReviewCallableSupply::ExternalRealization,
        5 => PackageReviewCallableSupply::TopLevelRequirement,
    }))
}

pub(in crate::encoding::recovery) fn callable_conformance(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyCallableConformance, Error> {
    Ok(PackagePolicyCallableConformance {
        trait_identity: nominal(reader)?,
        requirement_identity: nominal(reader)?,
        requirement_lifetime_partition: reader.sequence(4, |reader| reader.u32())?,
        trait_lifetime_arguments: reader.sequence(4, |reader| reader.u32())?,
        arguments: reader.sequence(8, type_identity)?,
        alias: reader.option(|reader| reader.string())?,
    })
}
