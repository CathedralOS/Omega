//! Boundaries, traits, providers, packages, authority, review requirements, services, and declaration subjects.

pub(in crate::read) mod authority;
pub(in crate::read) mod boundaries;
pub(crate) mod clause_selections;
pub(in crate::read) mod packages;
pub(in crate::read) mod provider_methods;
pub(in crate::read) mod provider_selections;
pub(in crate::read) mod providers;
pub(in crate::read) mod review_requirements;
#[path = "supply/services/services.rs"]
pub(crate) mod services;
pub(in crate::read) mod subjects;
pub(in crate::read) mod traits;
