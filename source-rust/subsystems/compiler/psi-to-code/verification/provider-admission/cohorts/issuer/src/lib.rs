//! Private issuer token held only by `provider-admission`.
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ProviderCohortIssuer(());

pub const PROVIDER_COHORT_ISSUER: ProviderCohortIssuer = ProviderCohortIssuer(());
