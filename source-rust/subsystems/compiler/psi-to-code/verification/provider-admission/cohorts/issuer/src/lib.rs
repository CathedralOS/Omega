// Zero-sized capability token held only by `provider-admission`.
//
// Separating this private-field token into its own tiny crate lets
// `provider-cohorts` expose sealed `issue`/`admit` constructors that only
// `provider-admission` can call, while downstream installation and codegen
// crates read the cohorts without depending on `provider-admission`.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ProviderCohortIssuer(()); // Private unit field prevents external construction.

pub const PROVIDER_COHORT_ISSUER: ProviderCohortIssuer = ProviderCohortIssuer(());
