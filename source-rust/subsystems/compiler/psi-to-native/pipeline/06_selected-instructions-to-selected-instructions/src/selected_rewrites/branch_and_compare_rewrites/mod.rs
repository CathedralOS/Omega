/*
We implement condition-state rewrites over the selected CFG: folding
`MaterializeBoolean*` instructions whose reached compare is compile-time
constant (`constant_boolean`), folding conditional-branch terminators whose
reached compare is compile-time constant (`constant_branch`), and removing dead,
redundant, or equivalent flag-publishing compares (`dead_compare`).
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "constant_boolean/constant_boolean.rs"]
pub(crate) mod constant_boolean;

#[path = "constant_branch/constant_branch.rs"]
pub(crate) mod constant_branch;

#[path = "dead_compare/dead_compare.rs"]
pub(crate) mod dead_compare;
