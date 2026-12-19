//! Provider records that Build, package review and the native compiler share:
//! the receiver's acceptance of a service declaration, the provider plan for one
//! provider type, service schema and target, and the selected plans with their
//! checked installation rows. Provider plans name native targets, so the source
//! compiler must not depend on this crate.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We organize the shared provider data model into three modules:
//   - `acceptance`: host-side acceptance of a package-owned service declaration
//     and its permitted terminal authority operations (`AcceptedSemanticBinding`).
//   - `plans`: the per-`(provider type, service schema, target)` `ProviderPlan`
//     carrier, its evaluated foreign bindings, schema coverage validation, and
//     canonical BLAKE3 commitments.
//   - `selections`: the normalized closure of selected plans (`SelectedProviderPlanFacts`)
//     plus installation-reach, specialization, and external-application evidence.
//
// Scope boundary: this crate is a pure data and validation boundary shared by
// Build, package review, and `psi-to-code`. Because `plans` and `selections`
// name concrete native targets, `source-to-psi` must stay strictly independent
// of this crate (the Psi/Omega firewall).

pub mod acceptance;
pub mod plans;
pub mod selections;
