// Dependency call lowering, target dependency reachability, cross-package
// declaration scope checks, and demanded layout-storage collection.

pub(super) mod declaration_scope_checks;
pub(super) mod dependency_calls;
pub(super) mod dependency_reach;
pub(super) mod layout_demand;
