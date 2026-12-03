/*
We implement the `SelectedLowering` optimization phase (`literal_folds` and
`selected_lowering`), folding incoming literal materializations into consumer
instructions admitted by the declarative pair-rule catalog. Optional replay
re-executes each committed step with the producer to check determinism.
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "literal_fold_rewrites/literal_folds/literal_folds.rs"]
pub(crate) mod literal_folds;

#[path = "literal_fold_rewrites/selected_lowering/selected_lowering.rs"]
pub(crate) mod selected_lowering;
