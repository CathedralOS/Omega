/*
  Native callback placement and registrar-import settlement
  (`settle_native_callback_placements`, `settle_installed_callback_placements`,
  `settle_callback_registrar_imports`).

  Rejoins each compiled callback artifact's Terminal interface to its selected
  calling application telescope and pairs ordered registrar occurrences with
  their outbound calling plans and selected import rows.
*/
mod operations;
mod placement;
pub use placement::settle_native_callback_placements;
mod installed_placement;
pub use installed_placement::settle_installed_callback_placements;
mod registrar_imports;
pub use operations::CallbackTerminalOperations;

pub use registrar_imports::{CallbackRegistrarOccurrence, settle_callback_registrar_imports};
