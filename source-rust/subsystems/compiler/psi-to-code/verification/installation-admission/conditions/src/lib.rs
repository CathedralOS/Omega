// We define the caller-supplied platform environment assumptions
// (`environment.rs`), the measured per-handler physical stack and arrival
// demand records (`interrupt_stack.rs`), and the `OMGINST2` binary review
// codec (`review.rs`). Installation admission checks these rows against the
// selected target, handler placements, and arrival domains.
//
// We intentionally treat environment assumptions as explicit caller premises
// rather than hardware observations, software-fault proofs, or resource
// grants. This crate validates only structural well-formedness (non-zero
// description digest, bounded non-control provenance strings, x86-64 target
// for interrupt delivery); binding them to a program's surviving installations
// belongs to `installation-admission`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
mod environment;
mod interrupt_stack;
mod review;

pub use review::decode_installation_assumptions;
#[cfg(test)]
pub use review::encode_installation_assumptions;

pub use environment::{
    BootstrapAssumptionInterval, BootstrapEnvironmentAssumption, InstallationEnvironmentAssumption,
    InterruptDeliveryInterval, X86InterruptDeliveryAssumption, X86InterruptDeliveryProfile,
};
pub use interrupt_stack::{
    InstalledArrivalStackDemand, InstalledBodyFaultPremises, InstalledInterruptStackRequirement,
    InstalledPhysicalStackRoot,
};
