// Frame geometry and target frame-protocol admission for native functions.
//
// We group the two frame-admission surfaces here: `frame_layout` validates
// submitted stack-frame geometry, and `frame_protocol` selects the ISA frame
// codec (`X86_64` or `Aarch64`) and carries the error vocabulary for checking
// canonical prologue/epilogue byte sequences against that geometry.

// This crate stops at admission and verification of submitted frame records.
// It never constructs or issues physical frame plans; physical layout and
// emission belong to the downstream frame-application and encoding stages.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
pub mod frame_layout;
pub mod frame_protocol;
