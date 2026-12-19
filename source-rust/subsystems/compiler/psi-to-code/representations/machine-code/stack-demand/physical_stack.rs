#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Physical stack extents and call edges retained after register allocation,
// together with whole-program stack demand composition.
//
// We capture each machine function's local stack frame extent, internal call
// edges (with the caller bytes live at the call site), and foreign call edges
// right after register allocation—before instruction bytes or object layout
// exist. `derive_physical_stack_demand` and `derive_cohort_physical_stack_demand`
// then walk the call graph iteratively from an entry machine to compute the
// worst-case stack ceiling, peak call path, contributing machines, and any
// hosted-stack obligations that cannot be bounded statically.
//
// Scope boundary: this module only composes pre-measured physical frame extents
// and call-site live bytes. It does not inspect encoded instruction bytes,
// compute object layout, or resolve indirect call targets—callers must supply
// a `PhysicalStackProgram` whose indirect calls were already resolved for the
// target entry (or shared cohort).
//
// Provenance: unit tests for call-graph composition, hosted propagation,
// callback accounting, and deep iterative DFS live in `tests.rs`.

use function_identity::MachineFunctionIdentity;
use semantic_vocabulary::MachineId;
use target::NativeTarget;
use target_vocabulary::CallSiteOwner;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalStackExtent {
    Finite(u64), // Proven upper bound on this function's local frame in bytes.
    /// The encoded instruction's local frame is known, but it calls a host
    /// routine whose frames require a loader stack.
    HostedInstruction {
        known_bytes: u64, // Counted toward `known_stack_bytes`, while forcing `requires_host_stack`.
    },
    Conflicting, // Multiple incompatible frame measurements were observed; fails closed.
    Unaccounted, // Missing frame measurement; fails closed rather than assuming zero.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalStackCall {
    pub target: MachineId,
    pub owner: CallSiteOwner,
    pub caller_live_bytes: u32, // Caller frame bytes live on the stack at this call site.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForeignStackExtent {
    /// The wrapper runs on the caller's stack. Its selected worker uses its own backing.
    FixedActivation {
        caller_bytes: Option<u64>, // None fails closed as `UnaccountedTerminalStack`.
    },
    None, // Syscalls or mechanisms that consume no caller-stack frames beyond `caller_live_bytes`.
    Admitted(provider_stack_contribution::AdmittedSameStackContribution), // Bounded provider contribution (may still carry hosted frames).
    Hosted {
        receipt: Option<[u8; 32]>, // Missing receipt fails closed as `InvalidPrivateFunctionIdentity`.
    },
    NativeBinding {
        bytes: std::num::NonZeroU64,
        commitment: provider_stack_contribution::SameStackContributionCommitment,
    },
    CompilerImport(target_vocabulary::CompilerImport), // Unbounded host import without a transferable receipt; target must match `program.target`.
}

impl ForeignStackExtent {
    pub fn from_binding(binding: &target_vocabulary::NormalizedForeignCallBinding) -> Self {
        use target_vocabulary::NormalizedForeignCallMechanism as Mechanism;
        match &binding.mechanism {
            Mechanism::Import {
                same_stack_contribution,
                ..
            }
            | Mechanism::Component {
                same_stack_contribution,
                ..
            }
            | Mechanism::Table {
                source: target_vocabulary::TableBindingSource::Provider(same_stack_contribution),
                ..
            } => Self::Admitted(same_stack_contribution.clone()),
            Mechanism::Table {
                source: target_vocabulary::TableBindingSource::BuildBinding { stack, receipt, .. },
                ..
            }
            | Mechanism::BuildImport { stack, receipt, .. } => {
                Self::from_native_binding(*stack, *receipt)
            }
            Mechanism::CompilerImport { import, .. } => Self::CompilerImport(*import),
            Mechanism::FixedActivation(_) => Self::FixedActivation {
                caller_bytes: binding.fixed_activation_stack_bytes(),
            },
            Mechanism::SystemCall(_) => Self::None,
        }
    }
    fn from_native_binding(
        stack: target_vocabulary::NativeBindingStack,
        receipt: [u8; 32],
    ) -> Self {
        match stack {
            target_vocabulary::NativeBindingStack::Hosted => Self::Hosted {
                receipt: Some(receipt),
            },
            target_vocabulary::NativeBindingStack::Bounded { bytes, .. } => Self::NativeBinding {
                bytes,
                commitment:
                    provider_stack_contribution::SameStackContributionCommitment::from_digest(
                        stack.commitment(),
                    ),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalForeignStackCall {
    pub owner: CallSiteOwner,
    pub caller_live_bytes: u32,
    pub extent: ForeignStackExtent,
    pub invoked_callbacks: Vec<MachineFunctionIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalStackFunction {
    pub machine: MachineId,
    pub local: LocalStackExtent,
    pub calls: Vec<PhysicalStackCall>,
    pub foreign_calls: Vec<PhysicalForeignStackCall>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalStackProgram {
    pub psi: TerminalPsiIdentity,
    pub target: NativeTarget,
    /// The invocation analysis resolved indirect calls for this entry.
    pub entry: MachineId,
    pub functions: Vec<PhysicalStackFunction>,
}

mod demand;
pub use demand::{
    StackDemand, StackDemandError, derive_cohort_physical_stack_demand,
    derive_physical_stack_demand,
};

#[cfg(test)]
mod tests;
