// Policy-row projections for public API declarations (traits, conformances, domains, propositions, consts, operators, and data).

use super::super::{
    public_api::declarations as encode,
    values::{declarations::*, identity::encode_nominal},
};
use super::Builder;
use crate::encoding::PackageReviewEncodingError;
use crate::record::PackagePolicyPublicApi;
use crate::record::PackagePolicyRowKind;

pub(super) fn project(
    builder: &mut Builder,
    api: &PackagePolicyPublicApi,
    baseline_schema: u16,
) -> Result<(), PackageReviewEncodingError> {
    let PackagePolicyPublicApi {
        traits,
        conformances,
        domains,
        propositions,
        consts,
        operators,
        data,
        type_aliases: _,
        mathematical_definitions: _,
    } = api;
    if builder.is_acceptance_only() {
        for value in domains {
            if value.has_restricted_issuance() {
                builder.push(
                    PackagePolicyRowKind::DomainIssuance,
                    false,
                    false,
                    |encoder| encode_nominal(encoder, &value.identity),
                    |encoder| encode::domain_issuance_row(encoder, value),
                )?;
            }
        }
        let _ = api
            .type_aliases_for_version(baseline_schema)
            .map_err(PackageReviewEncodingError::new)?;
        let _ = api
            .mathematical_definitions_for_version(baseline_schema)
            .map_err(PackageReviewEncodingError::new)?;
        return Ok(());
    }
    for value in traits {
        let has_projected_borrows = value
            .requirements
            .iter()
            .flat_map(|requirement| &requirement.returned_borrow_origins)
            .any(|origin| {
                matches!(
                    origin.origin,
                    crate::record::PackageReviewBorrowOrigin::Projected(_)
                )
            });
        let trait_schema = if has_projected_borrows {
            baseline_schema.min(crate::encoding::BASELINE_WITH_PROJECTED_BORROWS)
        } else {
            baseline_schema.min(crate::encoding::BASELINE_WITH_STRUCTURAL_PARAMETERS)
        };
        builder.push_versioned(
            (PackagePolicyRowKind::PublicTrait, trait_schema),
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::trait_shape(encoder, value, trait_schema),
        )?;
    }
    for value in conformances {
        builder.push(
            PackagePolicyRowKind::PublicConformance,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::conformance_shape(encoder, value),
        )?;
    }
    let domain_schema = if baseline_schema < crate::encoding::BASELINE_WITH_DOMAIN_REQUIREMENTS {
        crate::encoding::BASELINE_WITHOUT_STRUCTURAL_PARAMETERS
    } else if baseline_schema < crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS {
        crate::encoding::BASELINE_WITH_DOMAIN_REQUIREMENTS
    } else if baseline_schema < crate::encoding::BASELINE_WITH_DOMAIN_USES {
        crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS
    } else {
        crate::encoding::BASELINE_WITH_DOMAIN_USES
    };
    for value in domains {
        builder.push_versioned(
            (PackagePolicyRowKind::PublicDomain, domain_schema),
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::domain_shape(encoder, value, baseline_schema),
        )?;
        if value.has_restricted_issuance() {
            builder.push(
                PackagePolicyRowKind::DomainIssuance,
                false,
                false,
                |encoder| encode_nominal(encoder, &value.identity),
                |encoder| encode::domain_issuance_row(encoder, value),
            )?;
        }
    }
    for value in propositions {
        builder.push(
            PackagePolicyRowKind::PublicProposition,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode_proposition_shape(encoder, value),
        )?;
    }
    for value in consts {
        builder.push(
            PackagePolicyRowKind::PublicConst,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode_const_shape(encoder, value),
        )?;
    }
    for value in operators {
        builder.push(
            PackagePolicyRowKind::PublicOperator,
            false,
            false,
            |encoder| encode_operator_coordinate(encoder, &value.coordinate),
            |encoder| encode::operator_shape(encoder, value),
        )?;
    }
    for value in data {
        builder.push(
            PackagePolicyRowKind::PublicData,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::data_shape(encoder, value),
        )?;
    }
    for alias in api
        .type_aliases_for_version(baseline_schema)
        .map_err(PackageReviewEncodingError::new)?
        .into_iter()
        .flatten()
    {
        builder.push_versioned(
            (
                PackagePolicyRowKind::PublicTypeAlias,
                crate::encoding::BASELINE_WITH_TYPE_ALIASES,
            ),
            false,
            false,
            |encoder| encode_nominal(encoder, &alias.identity),
            |encoder| encode::type_alias(encoder, alias),
        )?;
    }
    for definition in api
        .mathematical_definitions_for_version(baseline_schema)
        .map_err(PackageReviewEncodingError::new)?
        .into_iter()
        .flatten()
    {
        builder.push_versioned(
            (
                PackagePolicyRowKind::PublicMathematicalDefinition,
                crate::encoding::BASELINE_WITH_MATHEMATICAL_DEFINITIONS,
            ),
            false,
            false,
            |encoder| encode_nominal(encoder, &definition.identity),
            |encoder| encode::mathematical_definition(encoder, definition),
        )?;
    }
    Ok(())
}
