/*
  Native evidence settlements against produced Terminal artifacts
  (`boundary_application_settlement`, `comparison_settlement`,
  `callback_settlement`, `entry_settlement`).

  Selects boundary realizations from canonical Terminal demands and Build rows,
  binds integer and IEEE float comparison occurrences to settled executions, and
  delegates callback and program-entry sidecar validation.
*/
pub mod boundary_application_settlement;
pub use crate::callback_settlement;
pub mod comparison_occurrences;

pub mod comparison_settlement;
pub use crate::entry_settlement;
