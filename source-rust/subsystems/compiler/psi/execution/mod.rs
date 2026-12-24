// We define the execution-layer schema and read-only queries carried inside a
// `Psi` module, grouped under `ExecutionDeclarations`.
//
// Directory map (mirrors `source/subsystems/compiler/psi/execution/`):
// - `declarations.rs`: top-level `ExecutionDeclarations` container.
// - `reach/`: closed callable values (`callable_values`), post-analysis call
//   reach (`callable_reach`, `static_reach`), root selection (`roots`), and
//   task activation demands (`task_activation`).
// - `semantics/`: declaration-vs-body contracts (`contracts`), dynamic dispatch
//   (`dynamic_dispatch`), existential package witnesses (`packages`),
//   single-participant protocol checks (`serial_protocol`), suspension
//   frontiers and loan graphs (`suspension`), and the unoptimized effect
//   inventory (`unoptimized_behavior`).
//
// Scope boundary: this module owns the portable schema records and pure queries
// over checked `Psi` modules. Interpretation, provider admission, and native
// codegen live in downstream crates.

mod declarations;
pub mod reach;
pub mod semantics;

pub use declarations::ExecutionDeclarations;
pub use reach::{callable_reach, callable_values, roots, static_reach, task_activation};
pub use semantics::dynamic_dispatch::{
    TerminalDynamicClaimPath, TerminalDynamicReferenceOrigin, TerminalDynamicReferenceRegion,
};
pub use semantics::packages::{
    TerminalPackageCatalog, TerminalPackageEvent, TerminalPackageOpening, TerminalPackageSchema,
    TerminalPackageSite,
};
pub use semantics::suspension::{
    TerminalSuspensionCallPlan, TerminalSuspensionCallSite, TerminalSuspensionCallTarget,
    TerminalSuspensionLiveValue, TerminalSuspensionLoan, TerminalSuspensionLoanBacking,
    TerminalSuspensionLoanCapture, TerminalSuspensionLoanResource, TerminalSuspensionLoans,
    TerminalSuspensionPlace, TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    TerminalSuspensionValueType, suspension_frontier_commitment,
};
pub use semantics::unoptimized_behavior;
