/*
We implement condition-state rewrites over the selected CFG: folding
`MaterializeBoolean*` instructions whose reached compare is compile-time
constant (`constant_boolean`), folding conditional-branch terminators whose
reached compare is compile-time constant (`constant_branch`), and removing dead,
redundant, or equivalent flag-publishing compares (`dead_compare`).
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

pub(crate) mod constant_boolean;

pub(crate) mod constant_branch;

pub(crate) mod dead_compare;
