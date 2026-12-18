// Declaration-side foundation checks run on a decoded `TerminalModule`:
// - `declaration_foundations` validates structural domains, services, boundary machines,
//   provider candidates, calling ABI signatures, and opaque representations.
// - `native_layouts` checks 1:1 agreement between record declarations and native layout reports.
// - `proof_scope` validates `ProofApplicationScope` declarations, callable headers, recursive
//   components, and machine state ownership.
// - `structural_type_foundations` validates structural type shapes, inline carriers, and
//   authored field/bit extents.
// - `target_layouts` and `unoptimized_behavior` cover target layout applications and unoptimized
//   behavior records.

// These checks enforce declaration integrity, non-empty identities, and cross-table agreement at
// wire admission; body-level checking and proof discharge live in the lowered-form checker.

#[path = "declaration_foundations/declaration_foundations.rs"]
pub(crate) mod declaration_foundations;
pub(crate) mod native_layouts;
pub(crate) mod proof_scope;
pub(crate) mod structural_type_foundations;
pub(crate) mod target_layouts;
pub(crate) mod unoptimized_behavior;
