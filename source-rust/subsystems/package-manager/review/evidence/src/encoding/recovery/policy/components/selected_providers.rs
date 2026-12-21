// Bounded recovery of selected-provider plans, rows, and declaration families.
//
// `PackagePolicySelectedProviders` enters through `recover_canonical_component!`
// with structural validation on one shared `Reader` budget. This file decodes
// the package/target envelope, provider plans, per-method rows, and complete
// declaration families, while its submodules decode service method entries
// (`service`), method signatures (`signature`), service authority/progress
// premises (`authority`), and target bindings (`bindings`). `target` validates
// the profile identity string directly against `TargetProfile::ALL` before
// returning.

use crate::encoding::recovery::policy::identity::service;
use crate::record::{
    PackagePolicyProviderFamily, PackagePolicyProviderFamilyCoordinate, PackagePolicyProviderPlan,
    PackagePolicyProviderRow, PackagePolicySelectedProviders, PackageReviewProviderFamilyCoverage,
    PackageReviewProviderGrantSelectorKind, PackageReviewProviderSelectionAuthority,
    PackageReviewSelectedInstallationReach,
};
pub(in crate::encoding::recovery) mod authority;
pub(in crate::encoding::recovery) mod bindings;
pub(in crate::encoding::recovery) mod service;
pub(in crate::encoding::recovery) mod signature;
pub(in crate::encoding::recovery) use service::method as service_method;

use super::{
    Error, PackagePolicyRecoveryLimits,
    identity::{nominal, package},
    intrinsic,
    reader::Reader,
};
use crate::encoding::SELECTED_PROVIDER_POLICY_MAGIC;

impl PackagePolicySelectedProviders {
    super::recover_canonical_component!(SELECTED_PROVIDER_POLICY_MAGIC, policy, validate,);
}

pub(in crate::encoding::recovery) fn policy(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicySelectedProviders, Error> {
    Ok(PackagePolicySelectedProviders {
        package: package(reader)?,
        target: target(reader)?,
        plans: reader.sequence(1, plan)?,
        families: reader.sequence(1, family)?,
        exports: reader.sequence(1, |reader| {
            Ok(crate::record::PackagePolicyProviderExport {
                service: service(reader)?,
                provider: nominal(reader)?,
                members: reader.sequence(1, |reader| Ok((reader.string()?, nominal(reader)?)))?,
            })
        })?,
        boundary_grants: reader.sequence(1, |reader| {
            use crate::record::PackagePolicyBoundaryGrantKind;
            Ok(crate::record::PackagePolicyBoundaryGrant {
                issuer: nominal(reader)?,
                kind: super::tag!(reader => {
                    0 => PackagePolicyBoundaryGrantKind::Provider,
                    1 => PackagePolicyBoundaryGrantKind::BoundaryRequirement,
                    2 => PackagePolicyBoundaryGrantKind::AcceptedMachine,
                }),
                subject: nominal(reader)?,
                application: reader.option(Reader::string)?,
            })
        })?,
    })
}

pub(in crate::encoding::recovery) fn target(
    reader: &mut Reader<'_>,
) -> Result<target::TargetProfile, Error> {
    let identity = reader.str_slice()?;
    target::TargetProfile::ALL
        .into_iter()
        .find(|profile| profile.identity().as_str() == identity)
        .ok_or(Error::InvalidValue)
}

pub(in crate::encoding::recovery) fn plan(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyProviderPlan, Error> {
    let plan_name = reader.string()?;
    let realizing_package = reader.option(package)?;
    let receiver = super::identity::service(reader)?;
    let provider_type = reader.string()?;
    let (provider_type_declaration, provider_application) =
        match reader.option(super::identity::provider_receiver)? {
            Some((declaration, application)) => (Some(declaration), application),
            None => (None, None),
        };
    Ok(PackagePolicyProviderPlan {
        plan_name,
        realizing_package,
        schema_declaration: receiver.declaration,
        schema_application: receiver.application,
        provider_type,
        provider_type_declaration,
        provider_application,
        target: reader.string()?,
        methods: reader.sequence(1, service::method)?,
        rows: reader.sequence(1, row)?,
        grants: reader.sequence(1, |reader| {
            Ok(super::tag!(reader => {
                0 => PackageReviewProviderGrantSelectorKind::PlanName,
                1 => PackageReviewProviderGrantSelectorKind::ProviderSlot,
                2 => PackageReviewProviderGrantSelectorKind::ProviderApplication(reader.option(Reader::string)?),
            }))
        })?,
    })
}

pub(in crate::encoding::recovery) fn row(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyProviderRow, Error> {
    Ok(PackagePolicyProviderRow {
        method: reader.string()?,
        requirement: nominal(reader)?,
        requirement_application: reader.option(Reader::string)?,
        realization: reader.option(nominal)?,
        native_build: reader.option(super::external::producer)?,
        requirement_lifetime_partition: reader.sequence(4, Reader::u32)?,
        binding: bindings::binding(reader)?,
        compiler_intrinsic_execution: reader.option(intrinsic::execution)?,
        installation_reach: reader.option(|reader| {
            Ok(PackageReviewSelectedInstallationReach {
                upper_bound: reader.sequence(41, service)?,
                resolved: reader.sequence(41, service)?,
            })
        })?,
        admitted_same_stack_bytes: reader.u64()?,
    })
}

pub(in crate::encoding::recovery) fn family(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyProviderFamily, Error> {
    Ok(PackagePolicyProviderFamily {
        family_identity: nominal(reader)?,
        provider_type_declaration: nominal(reader)?,
        target: target(reader)?,
        authority: super::tag!(reader => {
            0 => PackageReviewProviderSelectionAuthority::BuildOverride,
            1 => PackageReviewProviderSelectionAuthority::TargetDefault,
        }),
        coverage: super::tag!(reader => {
            0 => PackageReviewProviderFamilyCoverage::CompleteDeclarationFamily,
        }),
        coordinates: reader.sequence(53, |reader| {
            Ok(PackagePolicyProviderFamilyCoordinate {
                requirement_identity: reader.string()?,
                operator_declaration: nominal(reader)?,
                plan_index: reader.u32()?,
            })
        })?,
    })
}
