//! Product policy admission, declaration lookups, behavior exclusions, and layout scopes.

pub(super) mod behavior_exclusions;
#[path = "declaration_lookup/declaration_lookup.rs"]
pub(crate) mod declaration_lookup;
pub(super) mod declarations;
pub(crate) mod layout_scopes;
pub(super) mod product_policy;
pub(super) mod retained_application;
