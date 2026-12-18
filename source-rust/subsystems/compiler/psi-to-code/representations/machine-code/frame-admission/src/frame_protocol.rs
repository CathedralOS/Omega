// Selects the target frame-protocol codec and defines admission errors for frame-byte validation.

use register_environment::{FrameAbiPreservationConvention, frame_abi_preservation_convention};
use target::NativeTarget;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameProtocolCodec {
    X86_64,
    Aarch64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetFrameProtocolEncodingError {
    RootMismatch,
    UnsupportedPolicy,
    UnsupportedTarget,
    FunctionRosterMismatch,
    ByteArenaOverflow,
    UnsupportedReturnAddressCustody,
    X86(target_x86_64::X86_64FrameProtocolError),
    Aarch64(target_aarch64::Aarch64FrameProtocolError),
    NonCanonicalEncoding,
}

diagnostics::failed_display!(
    TargetFrameProtocolEncodingError,
    "target frame protocol encoding failed"
);

impl std::error::Error for TargetFrameProtocolEncodingError {}

// Maps a target's frame-preservation ABI to the ISA codec that knows how to
// reconstruct canonical prologue/epilogue bytes from submitted frame geometry.
// Returns `None` for targets without a supported frame preservation convention.
pub const fn frame_protocol_codec(target: NativeTarget) -> Option<FrameProtocolCodec> {
    match frame_abi_preservation_convention(target) {
        Some(
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64,
        ) => Some(FrameProtocolCodec::X86_64),
        Some(
            FrameAbiPreservationConvention::Aapcs64 | FrameAbiPreservationConvention::DarwinAapcs64,
        ) => Some(FrameProtocolCodec::Aarch64),
        None => None,
    }
}

// Reconstruct expected bytes from the submitted frame geometry. This replay
// retains the existing shared ISA recipes; it does not issue a physical plan.
