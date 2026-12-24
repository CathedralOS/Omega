// Capability token granting Stage 06 exclusive authority to construct
// `CheckedProgram` and `CheckedPublication`.
//
// `CheckerIssuer` has a private `()` field so no external crate can synthesize
// one; Stage 06 imports `CHECKER` when recording its accepted verdict.

// Scope boundary: downstream consumers depend on `checked_program`, which never
// returns a `CheckerIssuer`. `./target/release/xtask check-boundary` enforces that no crate
// outside Stage 06 imports this module.

#![forbid(unsafe_code)]

pub struct CheckerIssuer(());
pub const CHECKER: CheckerIssuer = CheckerIssuer(());
