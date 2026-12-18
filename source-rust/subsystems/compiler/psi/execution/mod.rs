// We define the execution-layer schema and read-only queries carried inside a
// `Psi` module, grouped under `ExecutionDeclarations`. This covers closed
// callable contracts and descriptors (`callable_values`), post-analysis call
// reach (`callable_reach`, `static_reach`), declaration-vs-body contract lookup
// (`contracts`), existential package witnesses (`packages`), root selection
// (`roots`), suspension frontiers and loan graphs (`suspension`), task
// activation demands (`task_activation`), single-participant protocol checks
// (`serial_protocol`), and the unoptimized effect inventory
// (`unoptimized_behavior`).

// Scope boundary: this module owns the portable schema records and pure queries
// over checked `Psi` modules. Interpretation, provider admission, and native
// codegen live in downstream crates.

pub mod callable_reach;
pub mod callable_values;
mod contracts;
mod declarations;
mod dynamic_dispatch;
mod packages;
pub mod roots;
mod serial_protocol;
pub mod static_reach;
mod suspension;
pub mod task_activation;
pub mod unoptimized_behavior;

pub use declarations::ExecutionDeclarations;
pub use dynamic_dispatch::{
    TerminalDynamicClaimPath, TerminalDynamicReferenceOrigin, TerminalDynamicReferenceRegion,
};
pub use packages::{
    TerminalPackageCatalog, TerminalPackageEvent, TerminalPackageOpening, TerminalPackageSchema,
    TerminalPackageSite,
};
pub use suspension::{
    TerminalSuspensionCallPlan, TerminalSuspensionCallSite, TerminalSuspensionCallTarget,
    TerminalSuspensionLiveValue, TerminalSuspensionLoan, TerminalSuspensionLoanBacking,
    TerminalSuspensionLoanCapture, TerminalSuspensionLoanResource, TerminalSuspensionLoans,
    TerminalSuspensionPlace, TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    TerminalSuspensionValueType, suspension_frontier_commitment,
};
