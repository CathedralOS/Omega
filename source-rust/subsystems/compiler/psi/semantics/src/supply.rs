//! Body services, domain issuance, logical providers, module analyses, packages, and provider candidates.

pub mod body_services;
pub(crate) mod domain_issuance;
#[path = "supply/logical_providers/logical_providers.rs"]
pub mod logical_providers;
#[path = "supply/module_analyses/module_analyses.rs"]
pub mod module_analyses;
#[path = "supply/packages/packages.rs"]
pub mod packages;
#[path = "supply/provider_candidates/provider_candidates.rs"]
pub mod provider_candidates;
