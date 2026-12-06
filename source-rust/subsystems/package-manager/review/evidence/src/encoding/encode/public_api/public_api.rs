// Public API declaration encoding sharing the enclosing baseline writer and budgets.

use crate::record::PackagePolicyPublicApi;
pub(super) mod declarations;
mod signatures;
use super::values::declarations::encode_proposition_shape;
use super::{PackageReviewEncodingError, encoder::Encoder};
pub(in crate::encoding) use declarations::conformance_shape;
pub(super) use signatures::{formal, type_parameter};

pub(in crate::encoding) fn public_api(
    encoder: &mut Encoder,
    api: &PackagePolicyPublicApi,
    baseline_schema: u16,
) -> Result<(), PackageReviewEncodingError> {
    encoder.sequence_field("traits", &api.traits, |encoder, shape| {
        declarations::trait_shape(encoder, shape, baseline_schema)
    })?;
    encoder.field("conformances", |encoder| {
        encoder.sequence(&api.conformances, declarations::conformance_shape)
    })?;
    encoder.sequence_field("domains", &api.domains, |encoder, domain| {
        declarations::domain_shape(encoder, domain, baseline_schema)
    })?;
    encoder.field("propositions", |encoder| {
        encoder.sequence(&api.propositions, encode_proposition_shape)
    })?;
    encoder.field("consts", |encoder| {
        encoder.sequence(&api.consts, super::values::declarations::encode_const_shape)
    })?;
    encoder.sequence_field("operators", &api.operators, declarations::operator_shape)?;
    encoder.sequence_field("data", &api.data, declarations::data_shape)?;
    if let Some(aliases) = api
        .type_aliases_for_version(baseline_schema)
        .map_err(PackageReviewEncodingError::new)?
    {
        encoder.sequence_field("type_aliases", aliases, declarations::type_alias)?;
    }
    if let Some(definitions) = api
        .mathematical_definitions_for_version(baseline_schema)
        .map_err(PackageReviewEncodingError::new)?
    {
        encoder.sequence_field(
            "mathematical_definitions",
            definitions,
            declarations::mathematical_definition,
        )?;
    }
    Ok(())
}
