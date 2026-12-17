//! Project the accepted boundary declarations and checked provider selections.
//! A package may disclose its public requirement without installing a
//! realization.

mod structural_data;

use super::super::services::ReviewedService;

/// Resolve the reviewed surface name of a published service directly from
/// [`ReviewedService`] metadata without reading `TypedTrees`.
#[allow(dead_code)]
pub(in crate::planning::package_review) fn surface_service_name_from_reviewed(
    service: &ReviewedService,
) -> &str {
    service
        .identity
        .application
        .as_ref()
        .map_or(service.identity.declaration.path.as_str(), |application| {
            application.canonical.as_str()
        })
}
