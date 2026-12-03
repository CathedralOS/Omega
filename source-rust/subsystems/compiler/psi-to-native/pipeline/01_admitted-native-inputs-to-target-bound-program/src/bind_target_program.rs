//! Stage 01 of the native pipeline: settle target provider selections, bind an
//! admitted program or component export to its target calling contracts, and
//! issue target-selected execution reach before native lowering.
//!
//! Callers enter through the single sealed [`bind`] entry point. Foreign
//! representations and internal stage modules stay behind this boundary:
//!
//! Only stage 00 imports the admission issuer:
//! ```compile_fail,E0432
//! use admitted_native_inputs_issuer::ADMITTER;
//! ```
//!
//! Internal stage modules are private:
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::calling_policy_plans;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::native_bindings;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::program_entry;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::published_application;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::target_supply;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_target_bound_program::native_execution;
//! ```
//!
//! Foreign crates and retired direct entry functions are not re-exported:
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_target_bound_program::CompositionMode;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_target_bound_program::ProviderExecutionOrigins;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_target_bound_program::CompilerIntrinsicExecutionIdentity;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_target_bound_program::PreparedNativeExecution;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_target_bound_program::select_published_providers;
//! ```
#![forbid(unsafe_code)]

// Canonical Terminal/native plan data and Build-row receipt normalization.
// Source inspection and nominations belong to the source coordinator; missing
// provider authority never becomes a source fallback or a fabricated proof.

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
use std::collections::BTreeMap;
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

/// Sealed Stage 01 binding requests accepted by [`bind`].
pub trait BindingRequest: sealed::BindingRequestSealed {}

/// Execute one Stage 01 target-binding request.
pub fn bind<R: BindingRequest>(request: R) -> Result<R::Output, R::Error> {
    request.execute()
}

/// Select native providers for one admitted program or package demand.
pub struct PublishedProviderSelection<Publisher> {
    pub demand: admitted_native_inputs::AdmittedProviderDemand<Publisher>,
    pub components: BTreeMap<
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    >,
}

impl<Publisher> sealed::BindingRequestSealed for PublishedProviderSelection<Publisher> {
    type Output = PublishedSelection<Publisher, SelectedExecution>;
    type Error = TargetPreparationError;

    fn execute(self) -> Result<Self::Output, Self::Error> {
        provider_selection::select_published_providers(self.demand, self.components)
    }
}

impl<Publisher> BindingRequest for PublishedProviderSelection<Publisher> {}

/// Settle one admitted program's entry, permissions and provider plans for its target.
pub struct PublishedApplicationBinding<'a, Publisher> {
    pub demand: admitted_native_inputs::AdmittedProviderDemand<Publisher>,
    pub settings: NativeApplicationSettings<'a>,
    pub components: BTreeMap<
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    >,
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
            self.demand,
            self.settings,
            self.components,
            self.behavior_exclusions,
        )
    }
}

impl<Publisher> BindingRequest for PublishedApplicationBinding<'_, Publisher> {}

/// Bind one separately compiled supplier export to its publication and crossing ABI.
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

/// Issue the target-selected execution reach for a retained native proposal.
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

/// Bind one reachable native callable against an already prepared program execution.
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
