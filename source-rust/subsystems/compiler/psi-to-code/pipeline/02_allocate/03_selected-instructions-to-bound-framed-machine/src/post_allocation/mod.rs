// Streaming allocation binds physical operands and selects legal machine forms
// per function. Explicit audits retain the validated plan and optimization run.

// Why we separate baseline alternative choice from post-allocation optimization:
//
// During baseline construction (`:UniqueApplicableChoice`), target applicability
// must identify a single legal alternative from the operand aliasing pattern
// alone (for example, whether an x86-64 two-address destination aliases the left
// source, the right source, both, or neither). Alternatives that clobber extra
// physical units not written by the baseline form — such as replacing a 10-byte
// `mov r64, 0` with a 3-byte `xor r32, r32` that clobbers `rflags` — cannot be
// chosen by local operand aliasing alone because they are only sound when those
// extra units are dead after the instruction.
//
// By constructing the complete physical unit footprint of a function first, our
// post-allocation optimization phase (`:DeclaredFormLiveness`) can compute exact
// physical-unit liveness directly over that function without reaching back to
// virtual-register live ranges or reading any other function. Both baseline construction and
// optimization-selected forms draw from the same ISA alternative table, keeping
// target instruction definitions in one place.

// Provenance and custody boundaries:
//
// We consume `RetainedAllocation` within native stage 07, including its settled
// preservation requirements and register environment. We publish `MachineBody`
// (`representations/post-allocation-machine/published`) for stage 09 frame
// planning, and return `RetainedPostAllocationMachine` separately only when the
// body retains stage inputs for explicit verification (`FixedFrameCorrespondence`).
// The common encoder (`native-encoding`) and backend machine emission read its
// current `PostAllocationMachineProgram`. That form owns physical choices and
// shares the exact unchanged function instruction/contract chunks. It retains no
// selected-program container or allocation callback.

macro_rules! stage_error_display {
    ($error:ty, $stage:literal) => {
        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "{}: {self:?}", $stage)
            }
        }

        impl std::error::Error for $error {}
    };
}

macro_rules! copied_accessors {
    ($($(#[$meta:meta])* $name:ident : $ty:ty),* $(,)?) => {
        $(
            $(#[$meta])*
            pub const fn $name(&self) -> $ty {
                self.$name
            }
        )*
    };
}

macro_rules! borrowed_accessors {
    ($($(#[$meta:meta])* $name:ident : $ty:ty),* $(,)?) => {
        $(
            $(#[$meta])*
            pub const fn $name(&self) -> &$ty {
                &self.$name
            }
        )*
    };
}

pub(crate) mod optimization;
pub(crate) mod plan;

use optimization::{PostAllocationMachineOptimizationError, PostAllocationMachineOptimizationRun};
use plan::{PostAllocationMachineError, ValidatedPostAllocationMachinePlan};

/// Optional replay evidence retained by stage 07 when the body requests
/// independent verification (`FixedFrameCorrespondence`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedPostAllocationMachine {
    identity: [u8; 32],
    machine: ValidatedPostAllocationMachinePlan, // Sealed post-allocation physical machine plan.
    optimization: PostAllocationMachineOptimizationRun, // Post-allocation optimization phase run evidence.
}

impl RetainedPostAllocationMachine {
    pub(crate) fn from_streamed_parts(
        identity: [u8; 32],
        machine: ValidatedPostAllocationMachinePlan,
        optimization: PostAllocationMachineOptimizationRun,
    ) -> Self {
        Self {
            identity,
            machine,
            optimization,
        }
    }

    pub const fn current_identity(&self) -> [u8; 32] {
        self.identity
    }

    borrowed_accessors! {
        machine: ValidatedPostAllocationMachinePlan,
        optimization: PostAllocationMachineOptimizationRun,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedPostAllocationMachinePipelineError {
    PostAllocation(PostAllocationMachineError),
    Optimization(PostAllocationMachineOptimizationError),
}

stage_error_display!(
    OptimizedPostAllocationMachinePipelineError,
    "optimized post-allocation machine staging failed"
);

impl OptimizedPostAllocationMachinePipelineError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::Optimization(
                PostAllocationMachineOptimizationError::NoExecutor { optimization }
                | PostAllocationMachineOptimizationError::TargetMismatch { optimization, .. },
            ) => Some(*optimization),
            Self::PostAllocation(_) | Self::Optimization(_) => None,
        }
    }
}
