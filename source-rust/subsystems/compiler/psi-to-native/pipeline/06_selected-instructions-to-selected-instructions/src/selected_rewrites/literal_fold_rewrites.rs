/*
We implement the `SelectedLowering` optimization phase (`literal_folds` and
`selected_lowering`), folding incoming literal materializations into consumer
instructions admitted by the declarative pair-rule catalog. Optional replay
re-executes each committed step with the producer to check determinism.
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

pub(crate) mod literal_folds;

pub(crate) mod selected_lowering;
