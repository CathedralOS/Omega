// Sealed callback and installed-interrupt cohort data types issued by
// `provider-admission` and consumed by downstream installation and codegen
// stages without linking `provider-admission` or `TerminalModule`.
//
// `placements` defines the pure callback placement records carried out of
// provider correspondence; `cohorts` wraps admitted entries, interrupt scopes,
// and helpers behind `issuer::ProviderCohortIssuer` so callers outside
// `provider-admission` can only construct empty cohorts; `helpers` provides
// flat CSR-indexed lookups (`Rows`, `Associations`, `PreparedHelperCohort`)
// shared between provider admission and installation admission.
//
// Scope boundary: this crate holds immutable data and pure cohort-level
// consistency checks only; it never inspects `TerminalModule` or performs
// target lowering.

//! Sealed callback and installed-interrupt cohorts issued by `provider-admission`.
//!
//! Downstream installation admission and post-selection compilation stages read
//! these records without linking provider admission or any earlier program form.
//! Only `provider-admission` holds `crate::issuer::ProviderCohortIssuer`:
//!
//! ```compile_fail,E0308
//! fn forge_callback_cohort(psi: terminal_psi::TerminalPsiIdentity) {
//!     let _ = provider_cohorts::AdmittedNativeCallbackCohort::issue((), psi, std::sync::Arc::from([]));
//! }
//! ```
//!
//! ```compile_fail,E0308
//! fn forge_interrupt_cohort(psi: terminal_psi::TerminalPsiIdentity) {
//!     let _ = provider_cohorts::AdmittedInstalledInterruptCohort::issue(
//!         (),
//!         psi,
//!         std::sync::Arc::from([]),
//!         std::sync::Arc::from([]),
//!         std::sync::Arc::from([]),
//!     );
//! }
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
#[path = "../issuer/src/lib.rs"]
pub mod issuer;

pub mod cohorts;
pub mod helpers;
pub mod placements;

pub use bound_installations::{
    BoundAcknowledgementInterruptEntry as AdmittedAcknowledgementInterruptEntry,
    BoundFatalInterruptEntry as AdmittedFatalInterruptEntry,
    BoundInterruptContextAnchor as AdmittedInterruptContextAnchor,
};
pub use cohorts::{
    AdmittedCallbackEntry, AdmittedInstalledEntryExecution, AdmittedInstalledInterruptCohort,
    AdmittedInstalledInterruptEntry, AdmittedInstalledInterruptHelper,
    AdmittedInstalledInterruptScope, AdmittedNativeCallbackArgument, AdmittedNativeCallbackCohort,
    InstalledInterruptNativeEntryProposal, NativeCallbackArgumentProposal,
};
pub use placements::{
    BoundCallbackPrivateMaterialization, NativeCallbackEntryParameter, NativeCallbackPlacement,
    PrivateCallbackDestinationApplication,
};
