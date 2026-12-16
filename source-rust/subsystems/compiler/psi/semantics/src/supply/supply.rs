//! Body services, domain issuance, logical providers, module analyses, packages, and provider candidates.

pub mod body_services;
pub(crate) mod domain_issuance;
#[path = "logical_providers/logical_providers.rs"]
pub mod logical_providers;
#[path = "module_analyses/module_analyses.rs"]
pub mod module_analyses;
#[path = "packages/packages.rs"]
pub mod packages;
#[path = "provider_candidates/provider_candidates.rs"]
pub mod provider_candidates;
