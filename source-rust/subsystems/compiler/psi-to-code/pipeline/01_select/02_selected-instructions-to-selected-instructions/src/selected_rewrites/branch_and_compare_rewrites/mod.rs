// We group the condition-state rewrites over the selected CFG under one entry
// point and re-export the shared rewrite helpers from `selected_rewrites::rewrites`:
// - `constant_boolean`: folds `MaterializeBoolean*` instructions whose reaching
//   compare evaluates to a compile-time constant.
// - `constant_branch`: folds conditional-branch terminators whose reaching
//   compare is compile-time constant into unconditional jumps.
// - `dead_compare`: removes flag-publishing compares that are dead, redundant,
//   or equivalent to an earlier live compare.

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "constant_boolean/constant_boolean.rs"]
pub(crate) mod constant_boolean;

#[path = "constant_branch/constant_branch.rs"]
pub(crate) mod constant_branch;

#[path = "dead_compare/dead_compare.rs"]
pub(crate) mod dead_compare;
