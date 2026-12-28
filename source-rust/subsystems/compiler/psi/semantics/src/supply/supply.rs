// Supply-side semantic services shared across checking and native admission.
// We group six concerns under one roof here: per-body service queries
// (`body_services`), domain issuance (`domain_issuance`), fixed logical
// provider selection (`logical_providers`), lazily shared per-module caches
// (`module_analyses`), existential package verification (`packages`), and
// declaration-level provider candidate matching (`provider_candidates`).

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

pub(crate) fn purge_thread_local_scratch() {
    module_analyses::purge_thread_local_scratch();
}
