//! Normalized Build choices, their accepted source and the observations of this execution.
use build_model::behavior_exclusions::AuthoredBehaviorExclusion;
use package_compilation::normalized_build_settings::EvaluatedBuildSettings;
use provider_choice_inputs::{NativeBuildSupply, ProviderSelection};
use source_compiler::representations::source_state::opaque_representations::OpaqueRepresentationSelection;
use source_declarations::source_selections::{
    RootBinding, ServiceAuditRegistration, TestGroupRegistration, WireCompatibilityDemand,
};
use symbols::root_grants::AuthoredRootGrant;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BuildConfig {
    pub settings: EvaluatedBuildSettings,
    pub grants: Vec<AuthoredRootGrant>,
    pub provider_selections: Vec<ProviderSelection>,
    pub default_provider_selections: Vec<ProviderSelection>,
    pub native_bindings: Vec<NativeBuildSupply>,
    pub native_binding_evaluation:
        Option<std::sync::Arc<build_model::receipts::NativeBuildEvaluation>>,
    pub opaque_representation_selections: Vec<OpaqueRepresentationSelection>,
    pub wire_compatibility_demands: Vec<WireCompatibilityDemand>,
    pub root_bindings: Vec<RootBinding>,
    pub behavior_exclusions: Vec<AuthoredBehaviorExclusion>,
    pub service_audits: Vec<ServiceAuditRegistration>,
    // Registered test groups (wiki/spec/build/testing.md). They select test
    // roots beside the application; they never become application roots.
    pub test_groups: Vec<TestGroupRegistration>,
}

/// The Build declaration and its callable identity in the program that ran.
/// After acquisition the same source can have a package-qualified name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutedBuildEntry {
    pub declaration: source_admission::RetainedDeclaration,
    pub callable_identity: String,
}

impl ExecutedBuildEntry {
    pub fn rejoin(
        &self,
        typed: &source_compiler::representations::source_state::TypedTrees,
    ) -> Result<symbols::SymbolHandle, Vec<diagnostics::Diagnostic>> {
        source_compiler::representations::source_state::source_subjects::rejoin_build_activation(
            typed,
            self.declaration.source().package_identity,
            &self.declaration,
        )
        .map_err(|reason| {
            vec![
                diagnostics::Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]
        })
    }
}

#[derive(Clone)]
pub struct ComputedBuildConfig {
    pub enabled_unsafe_atoms: language_core::core_vocabulary::UnsafeAtomSet,
    /// Published programs in execution order. Review can read their checked
    /// contracts without keeping the compiler's source trees alive.
    pub accepted_builds: Vec<terminal_codec::RetainedTerminalCode>,
    /// Authored Build declarations and their checked bodies in the final activation.
    /// Source acquisition may name the original capture after the Build has run.
    pub(crate) accepted_build_bodies: std::sync::Arc<
        [(
            source_admission::RetainedDeclaration,
            semantic_vocabulary::MachineId,
        )],
    >,
    /// The dependencies this checked Build activation waited for, in execution order.
    pub dependency_preparations: std::sync::Arc<build_model::receipts::DependencyPreparations>,
    pub config: BuildConfig,
    pub root_binding_requests: Vec<source_declarations::declaration_selection::ProductEntryBinding>,
    pub declared_product_selections:
        Vec<std::sync::Arc<source_declarations::declaration_selection::ProductDeclarationRequest>>,
    pub product_selection_requests:
        Vec<source_declarations::declaration_selection::ExecutedProductSelection>,
    pub native_formations: Vec<source_declarations::declaration_selection::NativeBindingFormation>,
    pub native_binding_requests:
        Vec<source_declarations::declaration_selection::ExecutedNativeBinding>,
    pub native_export_requests:
        Vec<source_declarations::declaration_selection::ExecutedNativeExport>,
    pub behavior_exclusion_requests:
        Vec<source_declarations::declaration_selection::ExecutedEnumExclusion>,
    pub project_declaration: Option<package_compilation::build_declarations::BuildDeclaration>,
    pub optimization_report_request:
        package_compilation::optimization_requests::OptimizationReportRequest,
    pub evaluation_usage: Option<build_model::contracts::BuildEvaluationUsage>,
    pub observation_summary: Option<package_compilation::BuildObservationSummary>,
    /// Exact declaration of the machine whose checked invocation returned this Build.
    pub executed_entry: Option<ExecutedBuildEntry>,
    pub generated_sources: Vec<build_consent::build_output::PackageGeneratedSource>,
}

// Retaining a judgment changes custody, not the meaning of Build's output.
// Fresh equivalent executions already compare by their values and observations;
// an Arc address must not become another output/cache identity.
impl ComputedBuildConfig {
    /// Independent executions can produce the same Product while their session
    /// sponsors report different storage peaks. Resource usage belongs to the invocation.
    pub fn same_product_and_observations(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        let Self {
            enabled_unsafe_atoms,
            accepted_builds: _,
            accepted_build_bodies: _,
            dependency_preparations,
            config,
            root_binding_requests,
            declared_product_selections,
            product_selection_requests,
            native_formations,
            native_binding_requests,
            native_export_requests,
            behavior_exclusion_requests,
            project_declaration,
            optimization_report_request,
            evaluation_usage: _,
            observation_summary,
            executed_entry,
            generated_sources,
        } = self;
        enabled_unsafe_atoms == &other.enabled_unsafe_atoms
            && (std::sync::Arc::ptr_eq(dependency_preparations, &other.dependency_preparations)
                || dependency_preparations == &other.dependency_preparations)
            && config == &other.config
            && root_binding_requests == &other.root_binding_requests
            && declared_product_selections == &other.declared_product_selections
            && product_selection_requests == &other.product_selection_requests
            && native_formations == &other.native_formations
            && native_binding_requests == &other.native_binding_requests
            && native_export_requests == &other.native_export_requests
            && behavior_exclusion_requests == &other.behavior_exclusion_requests
            && project_declaration == &other.project_declaration
            && optimization_report_request == &other.optimization_report_request
            && observation_summary == &other.observation_summary
            && executed_entry == &other.executed_entry
            && generated_sources == &other.generated_sources
    }
}

impl PartialEq for ComputedBuildConfig {
    fn eq(&self, other: &Self) -> bool {
        self.same_product_and_observations(other) && self.evaluation_usage == other.evaluation_usage
    }
}

impl Eq for ComputedBuildConfig {}

impl std::fmt::Debug for ComputedBuildConfig {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // A diagnostic describes the configuration, not every table and body
        // in the retained source judgment.
        formatter
            .debug_struct("ComputedBuildConfig")
            .field("enabled_unsafe_atoms", &self.enabled_unsafe_atoms)
            .field("accepted_builds", &self.accepted_builds.len())
            .field("dependency_preparations", &self.dependency_preparations)
            .field("config", &self.config)
            .field("root_binding_requests", &self.root_binding_requests)
            .field(
                "declared_product_selections",
                &self.declared_product_selections,
            )
            .field(
                "product_selection_requests",
                &self.product_selection_requests,
            )
            .field("native_formations", &self.native_formations)
            .field("native_binding_requests", &self.native_binding_requests)
            .field("native_export_requests", &self.native_export_requests)
            .field(
                "behavior_exclusion_requests",
                &self.behavior_exclusion_requests,
            )
            .field("project_declaration", &self.project_declaration)
            .field(
                "optimization_report_request",
                &self.optimization_report_request,
            )
            .field("evaluation_usage", &self.evaluation_usage)
            .field("observation_summary", &self.observation_summary)
            .field("executed_entry", &self.executed_entry)
            .field("generated_sources", &self.generated_sources)
            .finish()
    }
}

impl ComputedBuildConfig {
    pub fn selected_build_declaration(&self) -> Option<&source_admission::RetainedDeclaration> {
        self.executed_entry.as_ref().map(|entry| &entry.declaration)
    }

    pub fn selected_machine_identity(
        &self,
        typed: &source_compiler::representations::source_state::TypedTrees,
    ) -> Result<Option<String>, Vec<diagnostics::Diagnostic>> {
        self.executed_entry
            .as_ref()
            .map(|entry| {
                let selected = entry.rejoin(typed)?;
                let machine = typed.machine(selected).ok_or_else(|| {
                    vec![
                        diagnostics::Diagnostic::error(
                            "selected build machine disappeared before final checking",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                    ]
                })?;
                typed
                    .machine_callable_identity_text(machine)
                    .ok_or_else(|| {
                        vec![
                            diagnostics::Diagnostic::error(
                                "internal compiler error: selected build machine has no resolved callable ID",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::BuildEvaluationInvalid,
                            ),
                        ]
                    })
            })
            .transpose()
    }
}
