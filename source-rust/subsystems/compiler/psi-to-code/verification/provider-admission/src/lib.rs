// Admit every provider, compiler builtin, native binding, callback, static
// interrupt, and task activation reached by the selected entry against the
// canonical Terminal Psi artifact and the receiving authority policy.
//
// The crate is split into five module groups:
// - `admission`, `admission_source`, and `model`: top-level admission entry
//   point (`admit_native_providers`) and shared request/result carriers.
// - `authority`: terminal authority policy, package permission policies,
//   reachability review, and isolated execution grants.
// - `bindings`: compiler builtins, native binding settlements, source-evaluated
//   bindings, and external import settlements.
// - `entries`: callback entries, fixed activations, installed interrupt
//   helpers, static interrupts, and task activations.
// - `installation`: access lifecycles, synchronous adapter call graphs, and
//   provider installation admission and validation.
//
// Each admission pass produces sealed evidence carriers (such as
// `AdmittedNativeProviders`, `AdmittedBoundarySettlement`, and
// `AdmittedInstalledInterruptCohort`) that downstream `psi-to-code` lowering
// consumes without re-checking source or policy rules.

// Scope boundary: this crate only verifies and admits providers, entries, and
// boundary settlements against the canonical Terminal Psi artifact and
// authority policy. It never lowers machine code, fabricates native
// implementations for unproved declarations, or weakens a refusal to make an
// entry compile.

#![forbid(unsafe_code)]

#[path = "../admit_providers.rs"]
mod admission;
mod admission_source;
mod authority;
mod bindings;
mod entries;
mod installation;
mod model;

pub use entries::installed_interrupt_helpers;
pub use installation::provider_installation;

pub(crate) use authority::{
    isolated_execution, terminal_authority_permission_policy, terminal_authority_policy,
    terminal_authority_review,
};
pub(crate) use bindings::{
    compiler_builtins, native_binding_settlements, settlements, source_evaluated_bindings,
};
pub(crate) use entries::{
    callback_entries, fixed_activations, static_interrupts, task_activations,
};
pub(crate) use installation::{access_lifecycles, adapters};

pub(crate) use ::wire::digest_encoder;
pub use adapters::{
    AdmittedProgramProviderContext, retain_selected_provider_adapters,
    selected_synchronous_call_graph,
};
pub(crate) use admission::AdmittedTerminalMechanism;
pub use admission::{
    AdmittedNativeCallableAuthority, AdmittedNativeProviders, ProviderExecutionEvidence,
    admit_native_providers, realization_error,
};
pub use admission_source::{AdmissionSource, AdmittedProgramEntryCall, ComponentCallFacts};
pub use callback_entries::project_native_callback_arguments;
pub use compiler_builtins::{
    AdmittedTerminalIntrinsics, CompilerIntrinsicPlanProvenance, SettledCompilerBuiltin,
    admit_terminal_intrinsics, numeric_boundary_execution, validate_external_provider_owners,
};
pub use installation_conditions::{
    BootstrapAssumptionInterval, BootstrapEnvironmentAssumption, InstallationEnvironmentAssumption,
    InterruptDeliveryInterval, X86InterruptDeliveryAssumption, X86InterruptDeliveryProfile,
};
pub use isolated_execution::IsolatedExecutionGrant;
pub use model::{
    AdmittedBoundaryExecution, AdmittedBoundarySettlement, ExecutionEngine,
    NativeBoundaryRealization, NativeProviderSettlement, ProviderAdmissionRequest,
};
pub use numeric_intrinsic_admission::direct_numeric_target;
pub use provider_cohorts::{
    AdmittedCallbackEntry, AdmittedFatalInterruptEntry, AdmittedInstalledEntryExecution,
    AdmittedInstalledInterruptCohort, AdmittedInstalledInterruptEntry,
    AdmittedInstalledInterruptHelper, AdmittedInstalledInterruptScope,
    AdmittedInterruptContextAnchor, AdmittedNativeCallbackArgument, AdmittedNativeCallbackCohort,
    InstalledInterruptNativeEntryProposal, NativeCallbackArgumentProposal,
};
pub use provider_installation::{
    AdmittedProviderInstallation, ProviderInstallationError, SelectedProviderAdapter,
};
pub use source_evaluated_bindings::{
    PreparedSourceEvaluatedBindings, SourceEvaluatedImportSettlement,
    prepare_source_evaluated_bindings,
};
pub use task_activations::{ActivationDemandReport, validate_task_activations};
pub use terminal_authority_permission_policy::{
    TerminalAuthorityPermissionPolicy, TerminalAuthorityPermissionPolicyRow,
    terminal_authority_permission_policy_with_rows,
};
pub use terminal_authority_policy::{
    TerminalAuthorityPolicy, TerminalAuthorityPolicyBuildError, TerminalAuthorityPolicyRow,
    current_terminal_authority_policy, filesystem_host_permission_rows,
    terminal_authority_policy_with_rows, time_host_permission_rows,
};
pub(crate) use terminal_authority_policy::{
    conservative_syscall_terminal_mechanism, normalized_foreign_terminal_mechanism,
};
pub use terminal_authority_receipts::{
    CheckedPhysicalTerminalMechanismIdentity, TerminalMechanismIdentity,
};

pub mod terminal_authority_permissions {
    pub use super::terminal_authority_permission_policy::{
        admit_package_terminal_authority_permissions,
        validate_package_terminal_authority_permission_custody,
        validate_retained_package_terminal_authority_permissions,
    };
}
