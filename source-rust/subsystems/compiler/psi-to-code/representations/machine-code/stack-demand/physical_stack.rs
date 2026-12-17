//! Physical stack extents and call edges retained after register allocation.
use function_identity::MachineFunctionIdentity;
use semantic_vocabulary::MachineId;
use target::NativeTarget;
use target_vocabulary::CallSiteOwner;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalStackExtent {
    Finite(u64),
    /// The encoded instruction's local frame is known, but it calls a host
    /// routine whose frames require a loader stack.
    HostedInstruction {
        known_bytes: u64,
    },
    Conflicting,
    Unaccounted,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalStackCall {
    pub target: MachineId,
    pub owner: CallSiteOwner,
    pub caller_live_bytes: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForeignStackExtent {
    /// The wrapper runs on the caller's stack. Its selected worker uses its own backing.
    FixedActivation {
        caller_bytes: Option<u64>,
    },
    None,
    Admitted(provider_stack_contribution::AdmittedSameStackContribution),
    Hosted {
        receipt: Option<[u8; 32]>,
    },
    NativeBinding {
        bytes: std::num::NonZeroU64,
        commitment: provider_stack_contribution::SameStackContributionCommitment,
    },
    CompilerImport(target_vocabulary::CompilerImport),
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
