// We group the `SelectedLowering` optimization phase under one entry point and
// re-export shared rewrite helpers:
// - `literal_folds`: fixed-point execution, incremental reanalysis, and custody
//   accounting for literal-fold iterations.
// - `selected_lowering`: the declarative rule catalog and pair-rule engine
//   admitting `MaterializeI64` -> consumer folds.

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "literal_folds/literal_folds.rs"]
pub(crate) mod literal_folds;

#[path = "selected_lowering/selected_lowering.rs"]
pub(crate) mod selected_lowering;
