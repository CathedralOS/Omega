// Defines the error type for x86-64 sign-extended 32-bit immediate materialization (`mov r64, imm32`).

use register_model::RegisterViewId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86_64MovR64Imm32SignExtendedI64MaterializationError {
    NonCanonicalPhysicalModel,
    UnknownOrNonGpr64View(RegisterViewId),
    MalformedEncoding,
    EncodedFormMismatch,
}

wire::invalid_error_display!(
    X86_64MovR64Imm32SignExtendedI64MaterializationError,
    "x86-64 MOV-r64-imm32 sign-extended i64 materialization"
);
