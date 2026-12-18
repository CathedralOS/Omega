// We validate installation guards where retained handler bodies meet an
// installer's frame. Before register allocation, `admit_planned_guards`
// (`resources`) checks surviving installation operations and measured stack
// geometry against the admitted interrupt and callback cohorts to produce
// `PlannedInstallationResources`. After register allocation and frame layout,
// `BoundInstallationAuthority::verify` (`authority.rs`) composes arrival stack
// domains (`arrival.rs`) across architectural exception and NMI/MCE nesting
// histories and binds the receipt to the exact physical program digest and
// frame plan. Sibling modules compute register and CPU-state footprints
// (`cpu.rs`), verify closed RAM sources for installed memory obligations
// (`ram.rs`), and inspect selected control graphs, symbolic expressions, spill
// flow, and physical CPU/fault origins (`selected/`).
//
// We intentionally verify guard alignment, arrival stack composition, CPU/RAM
// closure, and selected-instruction provenance against already-admitted
// provider cohorts and frame plans; this crate does not discover providers,
// allocate registers, or emit machine code.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
pub mod arrival;
mod authority;
#[path = "../admit_installation_guards.rs"]
mod resources;

pub use authority::BoundInstallationAuthority;
pub use resources::{
    EntryInstallationResources, InstalledHandlerEntry, PlannedInstallationResources,
    admit_planned_guards,
};
pub mod cpu;
pub mod ram;
#[path = "selected/selected.rs"]
pub mod selected;
