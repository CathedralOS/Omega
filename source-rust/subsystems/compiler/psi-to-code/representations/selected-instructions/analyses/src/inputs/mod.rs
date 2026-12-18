// Input carriers, sealed selected-program views, stage handoff adapters, and
// bounded work-budget accounting shared across selected-instruction analyses.
//
// `selected_input` defines `SelectedProgramView` and the sealed
// `ValidatedSelectedAnalysis` marker; `optimization_input` bundles a program
// with its custody, register environment, selections, and pass budget; `handoff`
// translates staged analysis carriers to and from `selected_analysis_facts`;
// and `work_accounting` enforces checked step accumulation against pass budgets.

pub(crate) mod handoff;
pub(crate) mod optimization_input;
#[path = "selected_input/selected_input.rs"]
pub(crate) mod selected_input;
pub mod work_accounting;
