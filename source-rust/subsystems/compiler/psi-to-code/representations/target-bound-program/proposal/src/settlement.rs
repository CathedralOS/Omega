// Native evidence settlement against canonical Terminal Psi artifacts.
//
// Each submodule binds one class of target-neutral Terminal demand to its
// target-specific realization: `boundary_application_settlement` resolves
// boundary applications against selected Build provider plans or retained
// native bindings, `comparison_settlement` binds IEEE float and integer
// comparison occurrences to settled compiler intrinsics, and
// `comparison_occurrences` validates those comparison rosters back against
// the Terminal module and execution scope. Callback and program-entry sidecar
// validation are re-exported from the crate root so callers have one entry
// point for all settlement passes.

// Scope boundary: settlement only verifies and binds evidence that upstream
// Build selection and admission already produced. It does not synthesize
// provider plans, infer calling conventions, or lower Terminal operations to
// native code.
pub mod boundary_application_settlement;
pub use crate::callback_settlement;
pub mod comparison_occurrences;

pub mod comparison_settlement;
pub use crate::entry_settlement;
