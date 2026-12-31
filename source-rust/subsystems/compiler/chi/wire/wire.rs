//! Optional versioned `CHI\0` Version 1 binary wire codec.
//!
//! Encoding is deterministic for identical ordered inputs and strictly excludes
//! process pointers, live compiler handles, admission seals, trusted witnesses,
//! proof evidence, and deployment grants. Decoding checks magic, exact version,
//! reserved flags, resource limits, UTF-8, postorder acyclicity, and zero
//! trailing bytes, then routes through `chi-admission` via [`decode_and_admit_chi`].

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod decode;
mod encode;
pub mod error;
pub mod limits;

pub use error::{ChiDecodeAndAdmitError, ChiWireError, ChiWireErrorKind};
pub use limits::ChiDecodeLimits;

use chi::{AdmittedChi, ChiModule, ChiModuleView};
use chi_admission::{ReceivingEnvironment, admit_external_chi};

/// Exact 4-byte wire magic (`b"CHI\0"`).
pub const CHI_WIRE_MAGIC: [u8; 4] = *b"CHI\0";

/// Exact supported `CHI\0` wire format version (pre-release Version 1).
pub const CHI_WIRE_VERSION: u32 = 1;

/// Reserved flags word (must be zero in Version 1).
pub const CHI_WIRE_FLAGS: u32 = 0;

/// Deterministically encode `view` into `CHI\0` Version 1 wire bytes.
pub fn encode_chi(view: ChiModuleView<'_>) -> Result<Vec<u8>, ChiWireError> {
    encode::encode_module(view)
}

/// Decode `CHI\0` Version 1 wire bytes into an untrusted [`ChiModule`],
/// enforcing `limits` before allocating and rejecting malformed inputs fail-closed.
pub fn decode_chi(bytes: &[u8], limits: &ChiDecodeLimits) -> Result<ChiModule, ChiWireError> {
    decode::decode_module(bytes, limits)
}

/// Decode `CHI\0` wire bytes and validate them through the exact same
/// `chi-admission` external admission path used for in-memory `ChiBuilder` output.
pub fn decode_and_admit_chi(
    bytes: &[u8],
    limits: &ChiDecodeLimits,
    environment: &ReceivingEnvironment,
) -> Result<AdmittedChi, ChiDecodeAndAdmitError> {
    let untrusted = decode_chi(bytes, limits)?;
    let admitted = admit_external_chi(untrusted.view(), environment)?;
    Ok(admitted)
}
