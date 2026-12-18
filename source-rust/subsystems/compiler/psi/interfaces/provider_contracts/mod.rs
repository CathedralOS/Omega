// We hold the published interface records that connect boundary operator and trait
// requirements to their checked implementations across a Psi module. Each submodule
// owns one slice of that contract:
// - `providers`: provider instance requirements, candidate conformances, and parameter
//   refinements (`ProviderCandidateConformance`, `ProviderRefinement`).
// - `applications` and `application_demands`: ordered type/const boundary applications
//   and per-machine operation demand queries.
// - `conformances`: closed conformance applications, their schema/static-application
//   rows, and the canonical byte serialization that feeds both the FNV-1a report
//   fingerprint and the `v8` BLAKE3 commitment.
// - `external_providers` and `numeric_intrinsics`: foreign/intrinsic conformance
//   records and signature checks against `numerics::intrinsics`.
//
// All identity-bearing fields store module-local `TerminalIdentityIndex` handles,
// while commitments and validation resolve those indices through `TerminalIdentityTable`
// so digests depend on canonical text rather than table insertion order.
//
// We intentionally stop at data representation, canonical digesting, and structural
// validation. Overload resolution, conformance inference, and target provider selection
// belong to source checking and build planning upstream.

pub(crate) mod application_demands;
pub(crate) mod applications;
pub(crate) mod conformances;
pub(crate) mod external_providers;
pub(crate) mod numeric_intrinsics;
pub(crate) mod providers;
