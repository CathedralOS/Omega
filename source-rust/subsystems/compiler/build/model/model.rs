// Shared Build records exchanged across the source compiler, the native
// compiler, and the interpreter.
//
// We group the pure data and accounting vocabulary for compile-time Build
// evaluation here: immutable measurement and limit contracts (`contracts`),
// session sponsors and per-invocation RAII storage leases (`accounting`), Psi
// work-meter payment bindings (`work`), completed evaluation receipts
// (`receipts`), structured build-time values (`values`), compile-time evaluation
// admission (`admission`), and authored/published behavior exclusions
// (`behavior_exclusions`).

// Nothing in this crate executes a project Build, opens host files, or names a
// native target, so both compilers and the interpreter can depend on it without
// pulling in execution engines or backend crates.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod accounting;
pub mod admission;
pub mod behavior_exclusions;
pub mod contracts;
pub mod receipts;
pub mod values;
pub mod work;
