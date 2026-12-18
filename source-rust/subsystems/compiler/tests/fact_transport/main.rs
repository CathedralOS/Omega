//! Independent 4-tier E2E verification and 6-category mutation suite for
//! Zero Silent Fact Loss (`mbx test -p compiler --test fact_transport`).
//!
//! - Default mode enforces all invariants required on `main` and reports
//!   honest `supported`/`unsupported`/`unresolved`/`inapplicable` denominators.
//! - Strict mode (`OMEGA_FACT_TRANSPORT_STRICT=1`) additionally requires
//!   zero unexplained losses and zero unresolved/unsupported closure escapes.

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We organize end-to-end Zero Silent Fact Loss verification across four tiers
// backed by a shared opaque-box `harness`:
//   - `tier1_core_invariants`: positive/negative twins for arithmetic contracts,
//     relational value ranges, field/snapshot/restore ownership, `PSIOEVD\0`
//     seals, producer trust boundaries, and zero-overhead stage validators.
//   - `tier2_boundary_corners`: signed/unsigned edges, IEEE-754 identity vs
//     equality, runtime-index prefix invalidation, joins/ranked loops, `PSIOEXE\0`
//     identity records, `ValueRange`/`ValueOrder` corners, and `PsiLoadLimits`.
//   - `tier3_mutations_and_combos`: active 6-category fault injection (`MUT-1`..`MUT-6`)
//     and cross-boundary live `RetainedStageInputs` + native/Psi parity checks.
//   - `tier4_corpus_and_telemetry`: real benchmark workloads, isolated `M8`
//     work-counter/RSS telemetry, live native fact-transport closure gates, and
//     Rust vs Omega self-host seal differential parity.

// Scope Boundary
//
// We test fact transport exclusively through public compiler, codec, authorization,
// runtime, and `published-object-verification` surfaces. Unit tests for individual
// passes or wire codecs stay inside their owning crates.

mod harness;
mod tier1_core_invariants;
mod tier2_boundary_corners;
mod tier3_mutations_and_combos;
mod tier4_corpus_and_telemetry;
