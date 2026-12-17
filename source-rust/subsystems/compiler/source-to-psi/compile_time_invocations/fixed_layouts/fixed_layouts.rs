//! Run the layout policy selected by an actual storage occurrence. The policy
//! receives its complete schema and target; only a checked result becomes
//! geometry for that application and target.

mod placements;
mod reflection;
mod schema;
pub(crate) mod side_table;
mod validation;
