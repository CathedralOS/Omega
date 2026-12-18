// Declaration-level review helpers that map accepted source declarations, published
// services, and carried-type supplier commitments into canonical review identities
// without reading legacy `TypedTrees`. `declarations` owns fail-closed error helpers
// and nominal identity construction, `services` joins published `TerminalModule`
// services to their source-free declarations, and `carried_types` enforces unique
// per-target supplier source commitments.

pub(in crate::planning::package_review) mod carried_types;
pub(in crate::planning::package_review) mod declarations;
pub(in crate::planning::package_review) mod services;
