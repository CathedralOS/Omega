// Request inputs and admitted provider, interrupt, and callback carriers
// consumed by target lowering.
//
// Native realization supplies the request, selected settlements and boundary realizations.
// The admitted records (`AdmittedInstalledInterruptEntry`,
// `AdmittedInstalledInterruptScope`, `AdmittedNativeCallbackArgument`,
// `AdmittedCallbackEntry`, and `AdmittedBoundarySettlement`) carry sealed
// execution evidence rather than another program representation; their fields
// are constructed only after admission checks succeed.

use crate::ProviderExecutionEvidence;
use semantic_vocabulary::BoundaryMachineId;
use target_operations::{BoundaryRealization, BoundarySettlementRealization};

use super::{TerminalAuthorityPermissionPolicy, TerminalAuthorityPolicy};

#[derive(Debug, Clone, Copy)]
pub enum NativeBoundaryRealization<'execution> {
    Builtin(BoundaryRealization),
    NormalizedForeignCall(&'execution provider_stack_contribution::AdmittedSameStackContribution),
    Component {
        call: crate::ComponentCallFacts<'execution>,
        authority: &'execution super::AdmittedNativeCallableAuthority,
        locator: &'execution target::NormalizedComponentLocator,
        same_stack: &'execution provider_stack_contribution::AdmittedSameStackContribution,
    },
    SystemCall, // Direct kernel entry with no foreign callee on the receiver stack.
}

impl<'execution> From<BoundaryRealization> for NativeBoundaryRealization<'execution> {
    fn from(realization: BoundaryRealization) -> Self {
        Self::Builtin(realization)
    }
}

macro_rules! builtin_native_realization_conversion {
    ($realization:ty) => {
        impl<'execution> From<$realization> for NativeBoundaryRealization<'execution> {
            fn from(realization: $realization) -> Self {
                Self::Builtin(realization.into())
            }
        }
    };
}

builtin_native_realization_conversion!(target_operations::MetadataOnlyPortRealization);
builtin_native_realization_conversion!(target_operations::DirectPortReadU8Realization);
builtin_native_realization_conversion!(target_operations::LinuxWriteLineRealization);
builtin_native_realization_conversion!(target_operations::HostedExitProcessI32Realization);
builtin_native_realization_conversion!(target_operations::HostedReadByteRealization);
builtin_native_realization_conversion!(target_operations::ClaimCompletionOnlyRealization);

#[derive(Debug, Clone, Copy)]
pub struct NativeProviderSettlement<'execution> {
    pub provider_execution: &'execution dyn ProviderExecutionEvidence,
    pub provider_plan: &'execution build_providers::plans::ProviderPlan, // Complete selected-plan evidence; report identity alone cannot authorize a plan.
    pub realization: NativeBoundaryRealization<'execution>,
}

/// Psi runs its sealed worker operations in the interpreter. Native execution
/// must also supply a physical implementation for each of those operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionEngine {
    Psi,
    Native,
}

#[derive(Clone, Copy)]
pub struct ProviderAdmissionRequest<'request, 'execution> {
    pub engine: ExecutionEngine,
    pub profile: target::TargetProfile,
    pub bootstrap_entry: semantic_vocabulary::MachineId,
    pub program_provider_context:
        Option<&'request std::sync::Arc<super::AdmittedProgramProviderContext>>,
    pub installation_assumptions:
        &'request [installation_conditions::InstallationEnvironmentAssumption],
    pub selected_provider_plans: &'request build_providers::selections::SelectedProviderPlanFacts,
    pub checked_adapters: &'request [crate::SelectedProviderAdapter],
    pub external_binding_rows: &'request [calling_conventions::ExternalBindingRow],
    pub settlements: &'request [NativeProviderSettlement<'execution>],
    pub compiler_builtins: &'request [target_bound_program::builtins::SelectedCompilerBuiltin],
    pub native_bindings: &'request native_binding_admission::RetainedNativeBindings,
    pub native_callbacks: &'request [crate::NativeCallbackArgumentProposal],
    pub installed_interrupts: &'request [crate::InstalledInterruptNativeEntryProposal],
    pub callback_occurrences:
        &'request [provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal],
    pub installed_calling: &'request [calling_conventions::BoundaryCallingApplication],
    pub terminal_authority_policy: &'request TerminalAuthorityPolicy,
    pub terminal_authority_permission_policy: &'request Option<TerminalAuthorityPermissionPolicy>,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
}

impl ProviderAdmissionRequest<'_, '_> {
    pub fn target(&self) -> target::NativeTarget {
        self.profile.native_target()
    }
}

#[derive(Debug, Clone)]
pub struct AdmittedBoundarySettlement<'execution> {
    pub boundary: BoundaryMachineId,
    pub execution: AdmittedBoundaryExecution<'execution>,
    pub realization: BoundarySettlementRealization,
}

#[derive(Debug, Clone, Copy)]
pub enum AdmittedBoundaryExecution<'execution> {
    Provider(&'execution dyn crate::ProviderExecutionEvidence),
    CompilerBuiltin(super::SettledCompilerBuiltin),
    NativeBinding {
        execution: target_operations::NativeBindingExecution,
        schema: build_providers::plans::ServiceSchemaDigest,
    },
}
