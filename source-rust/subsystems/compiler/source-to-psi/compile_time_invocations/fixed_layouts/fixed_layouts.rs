// Reflects closed `data` declarations and `LayoutStorage<Value, Policy>` types
// into canonical `LayoutSchema` rosters (`reflection.rs`, `side_table.rs`),
// packs them into fixed-capacity `Schema` values (`schema.rs`), executes each
// policy's `plan` machine through `calls::side_table`, validates the returned
// `LayoutPlan` (`validation.rs`, `placements.rs`), and records checked
// `PreparedFixedLayoutEntry` rows onto `PreparedSideTable::fixed_layouts` in
// topological order (nested `LayoutStorage` fields first).

// Only fixed-extent layouts (`size_is_dynamic == false`) over closed,
// non-recursive types are admitted here. Dynamic layouts, quotient types
// lacking a selected representation, and recursive `data` or `LayoutStorage`
// dependency cycles fail closed.

mod placements;
mod reflection;
mod schema;
pub(crate) mod side_table;
mod tagged;
mod validation;
