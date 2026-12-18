// Validated encoding wrapper, register/flag/effect footprint, and refusal
// error variants shared by all AArch64 selected-form encoders.

use register_model::RegisterViewId;
use selected_instructions::MachineEncodedEffects;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Aarch64SelectedFormFootprint {
    pub register_reads: Vec<RegisterViewId>, // Operand views read by the emitted sequence.
    pub register_writes: Vec<RegisterViewId>, // Operand views defined by the emitted sequence.
    pub writes_nzcv: bool,                   // True if any emitted word modifies `NZCV` flags.
    pub encoded: MachineEncodedEffects,      // Full target-neutral effect summary for verification.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedAarch64SelectedFormEncoding {
    pub(crate) bytes: Vec<u8>, // Little-endian AArch64 instruction words (always a multiple of 4 bytes).
    pub(crate) footprint: Aarch64SelectedFormFootprint,
}

impl ValidatedAarch64SelectedFormEncoding {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub const fn footprint(&self) -> &Aarch64SelectedFormFootprint {
        &self.footprint
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Aarch64SelectedFormEncodingError {
    NonCanonicalPhysicalModel,
    LayoutDependentForm,
    AlternativeMismatch,
    OperandCountMismatch,
    UnknownOrNonGpr64View(RegisterViewId),
    IntegerOutsideI64Bits,
    ImmediateOutsideU12,
    BranchDisplacementMisaligned,
    BranchDisplacementOutsideImm19,
    BranchDisplacementOutsideImm26,
    MalformedEncoding,
    EncodedFormMismatch,
}

impl std::fmt::Display for Aarch64SelectedFormEncodingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "invalid AArch64 selected-form encoding: {self:?}"
        )
    }
}

impl std::error::Error for Aarch64SelectedFormEncodingError {}
