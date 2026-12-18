// Projects public API declarations (traits, conformances, domains, propositions,
// consts, operators, data, type aliases, and math definitions) into policy rows.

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
) -> Result<(), PackageReviewEncodingError> {
    let PackagePolicyPublicApi {
        traits,
        conformances,
        domains,
        propositions,
        consts,
        operators,
        data,
        type_aliases,
        mathematical_definitions,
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
        return Ok(());
    }
    for value in traits {
        builder.push(
            PackagePolicyRowKind::PublicTrait,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::trait_shape(encoder, value),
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
    for value in domains {
        builder.push(
            PackagePolicyRowKind::PublicDomain,
            false,
            false,
            |encoder| encode_nominal(encoder, &value.identity),
            |encoder| encode::domain_shape(encoder, value),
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
    for alias in type_aliases {
        builder.push(
            PackagePolicyRowKind::PublicTypeAlias,
            false,
            false,
            |encoder| encode_nominal(encoder, &alias.identity),
            |encoder| encode::type_alias(encoder, alias),
        )?;
    }
    for definition in mathematical_definitions {
        builder.push(
            PackagePolicyRowKind::PublicMathematicalDefinition,
            false,
            false,
            |encoder| encode_nominal(encoder, &definition.identity),
            |encoder| encode::mathematical_definition(encoder, definition),
        )?;
    }
    Ok(())
}
