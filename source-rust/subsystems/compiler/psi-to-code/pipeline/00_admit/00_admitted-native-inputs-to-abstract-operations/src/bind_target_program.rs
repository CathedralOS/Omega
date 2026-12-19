//! Stage 01 of the native pipeline: resolves target provider choices, binds
//! accepted programs or component exports to target calling conventions, and
//! computes target-specific reachable code before native lowering.
//!
//! Callers enter only through [`bind`]. Foreign types and internal modules
//! stay private:
//!
//! Internal stage modules are private:
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::calling_policy_plans;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::native_bindings;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::program_entry;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::published_application;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::target_supply;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::native_execution;
//! ```
//!
//! Foreign crates and retired direct entry functions are not re-exported:
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::CompositionMode;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::ProviderExecutionOrigins;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::CompilerIntrinsicExecutionIdentity;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::PreparedNativeExecution;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::select_published_providers;
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism:
// This crate is the admission and target-binding entry stage of `psi-to-code`. Every binding
// operation enters through `bind()` with one of the sealed `BindingRequest` payloads below:
// `PublishedProviderSelection` resolves target providers from issued demand and verified
// components; `PublishedApplicationBinding` and `PublishedCohortApplicationBinding` bind an
// accepted program (plus optional free-Unit test cohort roots) into a retained artifact and
// permission policy; `ComponentExportBinding` binds a separately compiled supplier export to its
// target ABI; and `ProgramExecutionPreparation` / `CallableExecutionPreparation` compute the
// target-reachable execution scope and bind individual callables. `scalar_applications` and
// `abstract_lowering` sit beside `bind()` to close build-time scalar applications and lower
// admitted native inputs to `AbstractOperationPlan`.
//
// Scope boundary:
// We normalize Terminal/native plans and Build receipts here, never inspect source text, and
// never fall back to source or fabricate a proof when provider permission is missing. Source
// inspection belongs to the source coordinator. Internal stage modules (`calling_policy_plans`,
// `native_bindings`, `program_entry`, `published_application`, `target_supply`, `native_execution`)
// and foreign helper types remain private, enforced by the `compile_fail` doc-tests above.

#[path = "../scalar-applications/src/scalar_applications.rs"]
pub mod scalar_applications;

#[path = "abstract_lowering/lower_program.rs"]
pub mod abstract_lowering;
#[path = "calling_policy_plans/calling_policy_plans.rs"]
mod calling_policy_plans;
mod execution;
mod folded_entry;
#[path = "native_bindings/mod.rs"]
mod native_bindings;
#[path = "native_execution/native_execution.rs"]
mod native_execution;
#[path = "providers/package_review.rs"]
mod package_review;
#[path = "program_entry/program_entry.rs"]
mod program_entry;
#[path = "providers/provider_execution_inputs.rs"]
mod provider_execution_inputs;
#[path = "providers/provider_rows.rs"]
mod provider_rows;
#[path = "providers/provider_selection.rs"]
mod provider_selection;
#[path = "published_application/published_application.rs"]
mod published_application;
mod selected_execution;
#[path = "target_supply/target_supply.rs"]
mod target_supply;

use diagnostics::Diagnostic;
use std::sync::Arc;

pub use native_execution::BoundNativeCallable;
pub use package_review::{
    PackageTargetReview, ReviewedNativeBinding, ReviewedNativeBindings, ReviewedNumericBinding,
    ReviewedProviderRow,
};
pub use provider_selection::{PublishedSelection, TargetPreparationError};
pub use published_application::NativeApplicationSettings;
pub use selected_execution::{SelectedExecution, SelectedProviderResult};
pub use target_supply::{MissingTargetSupplies, SelectedProviderRealization};

mod sealed {
    pub trait BindingRequestSealed {
        type Output;
        type Error;

        fn execute(self) -> Result<Self::Output, Self::Error>;
    }
}

/// Stage 01 binding requests accepted by [`bind`].
pub trait BindingRequest: sealed::BindingRequestSealed {}

/// Runs one Stage 01 target-binding request.
pub fn bind<R: BindingRequest>(request: R) -> Result<R::Output, R::Error> {
    request.execute()
}

/// Selects native providers for an accepted program or package.
pub struct PublishedProviderSelection<Publisher> {
    pub authorization: psi_authorization::AdmittedTerminalArtifact,
    pub demand: provider_demand::IssuedProviderDemand<Publisher>,
    pub components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    )>,
}

impl<Publisher> sealed::BindingRequestSealed for PublishedProviderSelection<Publisher> {
    type Output = PublishedSelection<Publisher, SelectedExecution>;
    type Error = TargetPreparationError;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        provider_selection::select_published_providers(
            self.authorization,
            self.demand,
            self.components,
        )
    }
}

impl<Publisher> BindingRequest for PublishedProviderSelection<Publisher> {}

/// Resolves an accepted program's entry, permissions, and provider plans for its target.
pub struct PublishedApplicationBinding<'a, Publisher> {
    pub authorization: psi_authorization::AdmittedTerminalArtifact,
    pub demand: provider_demand::IssuedProviderDemand<Publisher>,
    pub settings: NativeApplicationSettings<'a>,
    pub components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    )>,
    pub behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
}

impl<Publisher> sealed::BindingRequestSealed for PublishedApplicationBinding<'_, Publisher> {
    type Output = (
        target_bound_proposal::RetainedTerminalArtifact,
        provider_admission::TerminalAuthorityPermissionPolicy,
    );
    type Error = TargetPreparationError;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        published_application::bind_published_application(
            self.authorization,
            self.demand,
            self.settings,
            self.components,
            self.behavior_exclusions,
            &[],
        )
    }
}

impl<Publisher> BindingRequest for PublishedApplicationBinding<'_, Publisher> {}

/// Resolves an accepted cohort of free-Unit test entries sharing providers and target settings.
pub struct PublishedCohortApplicationBinding<'a, Publisher> {
    pub authorization: psi_authorization::AdmittedTerminalArtifact,
    pub demand: provider_demand::IssuedProviderDemand<Publisher>,
    pub settings: NativeApplicationSettings<'a>,
    pub components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    )>,
    pub behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
    pub cohort_extra_roots: &'a [semantic_vocabulary::MachineId],
}

impl<Publisher> sealed::BindingRequestSealed for PublishedCohortApplicationBinding<'_, Publisher> {
    type Output = (
        target_bound_proposal::RetainedTerminalArtifact,
        provider_admission::TerminalAuthorityPermissionPolicy,
    );
    type Error = TargetPreparationError;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        published_application::bind_published_application(
            self.authorization,
            self.demand,
            self.settings,
            self.components,
            self.behavior_exclusions,
            self.cohort_extra_roots,
        )
    }
}

impl<Publisher> BindingRequest for PublishedCohortApplicationBinding<'_, Publisher> {}

/// Binds a separately compiled supplier export to its target ABI.
pub struct ComponentExportBinding<'a, Publisher> {
    pub selection: &'a PublishedSelection<Publisher, SelectedExecution>,
    pub selected: &'a psi_provider_selections::AdmittedComponentProvider,
    pub settings: NativeApplicationSettings<'a>,
    pub behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
}

impl<Publisher> sealed::BindingRequestSealed for ComponentExportBinding<'_, Publisher> {
    type Output = (
        target_bound_proposal::RetainedTerminalArtifact,
        provider_admission::TerminalAuthorityPermissionPolicy,
    );
    type Error = Vec<Diagnostic>;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        published_application::bind_component_export(
            self.selection,
            self.selected,
            self.settings,
            self.behavior_exclusions,
        )
    }
}

impl<Publisher> BindingRequest for ComponentExportBinding<'_, Publisher> {}

/// Computes the target-selected reachable code for a native proposal.
pub struct ProgramExecutionPreparation<'a> {
    pub proposal: &'a target_bound_proposal::TerminalNativeRealizationProposal,
    pub authorization: &'a psi_authorization::AdmittedTerminalArtifact,
}

impl sealed::BindingRequestSealed for ProgramExecutionPreparation<'_> {
    type Output = target_bound_program::PreparedNativeExecution;
    type Error = Vec<Diagnostic>;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        native_execution::prepare_program(self.proposal, self.authorization)
    }
}

impl BindingRequest for ProgramExecutionPreparation<'_> {}

/// Binds one reachable native callable to a prepared program execution.
pub struct CallableExecutionPreparation<'a> {
    pub proposal: &'a target_bound_proposal::TerminalNativeRealizationProposal,
    pub execution: &'a target_bound_program::PreparedNativeExecution,
    pub artifact: &'a terminal_codec::CanonicalTerminalArtifact,
    pub entry: terminal_psi::TargetMachineCallable,
}

impl<'a> sealed::BindingRequestSealed for CallableExecutionPreparation<'a> {
    type Output = BoundNativeCallable<'a>;
    type Error = Vec<Diagnostic>;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        native_execution::prepare_callable(self.proposal, self.execution, self.artifact, self.entry)
    }
}

impl BindingRequest for CallableExecutionPreparation<'_> {}

/// Internal planning and entry-selection helpers exposed only for integration tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::execution::{NativeProgramPlanningError, plan_target_execution};
    pub use crate::program_entry::SelectedCompilerProgramEntry;
    pub use crate::target_supply::{
        TargetSupplyExecutionInputs, TargetSupplyRealizationRequest, realize_target_supply,
    };
}
