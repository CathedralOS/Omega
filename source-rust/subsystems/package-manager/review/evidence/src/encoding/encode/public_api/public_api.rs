// Canonical encoding for `PackagePolicyPublicApi` and shared declaration
// signature helpers.
//
// `public_api` emits the nine public-surface tables (`traits`, `conformances`,
// `domains`, `propositions`, `consts`, `operators`, `data`, `type_aliases`, and
// `mathematical_definitions`) in fixed order under the enclosing `Encoder`.
// Individual declaration shapes live in `declarations`, while reusable formal,
// type-parameter, and machine-contract helpers live in `signatures` and are
// re-exported here for `callable_policy`, `calling`, `representation`,
// `terminal_permissions`, and `selected_providers`.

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
) -> Result<(), PackageReviewEncodingError> {
    encoder.sequence_field("traits", &api.traits, declarations::trait_shape)?;
    encoder.field("conformances", |encoder| {
        encoder.sequence(&api.conformances, declarations::conformance_shape)
    })?;
    encoder.sequence_field("domains", &api.domains, declarations::domain_shape)?;
    encoder.field("propositions", |encoder| {
        encoder.sequence(&api.propositions, encode_proposition_shape)
    })?;
    encoder.field("consts", |encoder| {
        encoder.sequence(&api.consts, super::values::declarations::encode_const_shape)
    })?;
    encoder.sequence_field("operators", &api.operators, declarations::operator_shape)?;
    encoder.sequence_field("data", &api.data, declarations::data_shape)?;
    encoder.sequence_field("type_aliases", &api.type_aliases, declarations::type_alias)?;
    encoder.sequence_field(
        "mathematical_definitions",
        &api.mathematical_definitions,
        declarations::mathematical_definition,
    )
}
