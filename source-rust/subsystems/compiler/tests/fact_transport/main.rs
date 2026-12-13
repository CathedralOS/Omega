//! Independent 4-tier E2E verification and 6-category mutation suite for
//! Zero Silent Fact Loss (`mbx test -p compiler --test fact_transport`).
//!
//! - Default mode enforces all invariants required on `main` and reports
//!   honest `supported`/`unsupported`/`unresolved`/`inapplicable` denominators.
//! - Strict mode (`OMEGA_FACT_TRANSPORT_STRICT=1`) additionally requires
//!   zero unexplained losses and zero unresolved/unsupported closure escapes.

mod harness;
mod tier1_core_invariants;
mod tier2_boundary_corners;
mod tier3_mutations_and_combos;
mod tier4_corpus_and_telemetry;
