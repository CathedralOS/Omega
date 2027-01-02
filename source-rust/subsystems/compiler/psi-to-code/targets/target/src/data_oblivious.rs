//! Target-owned data-independent timing (DIT/DOIT) hardware timing models for secret data.
//!
//! Secret scalar values (`Classified<T, Secret>` / `Secret<T>`) require an admitted
//! hardware timing model so every emitted instruction operating on secret operands
//! executes with data-independent timing and no secret-dependent control flow or
//! memory addressing. Targets without an admitted model fail closed.

use crate::Architecture;

/// Admitted hardware timing model for data-oblivious execution of secret scalars.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataObliviousTimingModel {
    /// x86-64 Data Operand Independent Timing (DOIT) instruction subset.
    X86_64Doit,
    /// AArch64 Data Independent Timing (DIT) instruction subset.
    Aarch64Dit,
    /// Target lacks an admitted data-independent timing model and must fail closed
    /// when live secret values are present.
    Unsupported,
}

impl DataObliviousTimingModel {
    /// Returns the admitted data-oblivious timing model for `architecture`.
    pub const fn for_architecture(architecture: Architecture) -> Self {
        match architecture {
            Architecture::X86_64 => Self::X86_64Doit,
            Architecture::Aarch64 => Self::Aarch64Dit,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Self::Unsupported,
        }
    }

    /// Whether this timing model admits native realization of live secret values.
    pub const fn supports_secret_data(self) -> bool {
        match self {
            Self::X86_64Doit | Self::Aarch64Dit => true,
            Self::Unsupported => false,
        }
    }
}

/// Returns whether `architecture` has an admitted data-independent timing model
/// for native realization of live secret scalars.
pub const fn supports_secret_data(architecture: Architecture) -> bool {
    DataObliviousTimingModel::for_architecture(architecture).supports_secret_data()
}

/// Failure classification emitted by mandatory target DIT/DOIT admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecretTimingViolationKind {
    UnsupportedTargetArchitecture(Architecture),
    SecretControlFlow,
    SecretMemoryAddressing,
    SecretShiftCount,
    SecretVariableTimeDivideOrRemainder,
    SecretTrappingOperation,
    UnadmittedSecretInstruction,
    MissingTimingFeature,
    UnprotectedTimingState,
    UnsynchronizedTimingState,
    UnrestoredTimingState,
    InvalidTimingRestore,
    TimingStateJoinMismatch,
}

impl SecretTimingViolationKind {
    pub const fn summary(self) -> &'static str {
        match self {
            Self::UnsupportedTargetArchitecture(_) => {
                "target lacks an admitted data-independent timing (DIT/DOIT) hardware model for secret data"
            }
            Self::SecretControlFlow => {
                "secret-dependent control flow or indirect branch/call is forbidden"
            }
            Self::SecretMemoryAddressing => {
                "secret-dependent memory address or index operand is forbidden"
            }
            Self::SecretShiftCount => "secret-dependent variable shift count operand is forbidden",
            Self::SecretVariableTimeDivideOrRemainder => {
                "variable-time integer division or remainder on secret operands is forbidden"
            }
            Self::SecretTrappingOperation => "trapping operation on secret operands is forbidden",
            Self::UnadmittedSecretInstruction => {
                "instruction is not admitted for secret operands under the target DIT/DOIT timing model"
            }
            Self::MissingTimingFeature => {
                "required processor timing-state feature or environment evidence is disabled, unguarded, or unavailable"
            }
            Self::UnprotectedTimingState => {
                "secret-dependent operation lacks active processor timing protection on every incoming path"
            }
            Self::UnsynchronizedTimingState => {
                "processor timing state was enabled without completing target-required synchronization before secret use"
            }
            Self::UnrestoredTimingState => {
                "owned processor timing-state obligation was not restored before exit, opaque call, or park"
            }
            Self::InvalidTimingRestore => {
                "processor timing-state restoration violated save provenance, LIFO ownership, or attempted an unsafe clear"
            }
            Self::TimingStateJoinMismatch => {
                "control-flow join merges incompatible owned processor timing-state obligation stacks"
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admitted_architectures_match_dit_doit_policy() {
        assert_eq!(
            DataObliviousTimingModel::for_architecture(Architecture::X86_64),
            DataObliviousTimingModel::X86_64Doit
        );
        assert_eq!(
            DataObliviousTimingModel::for_architecture(Architecture::Aarch64),
            DataObliviousTimingModel::Aarch64Dit
        );
        assert!(supports_secret_data(Architecture::X86_64));
        assert!(supports_secret_data(Architecture::Aarch64));
        for unsupported in [
            Architecture::Wasm32,
            Architecture::Wasm64,
            Architecture::Riscv64,
            Architecture::Alpha,
        ] {
            assert_eq!(
                DataObliviousTimingModel::for_architecture(unsupported),
                DataObliviousTimingModel::Unsupported
            );
            assert!(!supports_secret_data(unsupported));
        }
    }
}
