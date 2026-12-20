// Orchestrates end-to-end Product compilation over frozen `SyntaxTrees` and
// Stage 02–04 additive side-tables (`compile_product_via_side_tables`,
// `compile_product_via_side_tables_with_imported_interfaces`,
// `compile_test_cohort`, and `compile_product_for_review`).
// `prepare_product_from_side_tables` admits Build policy, provider selections,
// dependency defaults, native supplies, root/callback bindings, and layout
// target scopes (`policy/`, `providers/`, `bindings/`, `entries/`,
// `judge_product_roster.rs`). `execution::compile_product_for_extent_target` then drives
// Stage 02 resolution, cross-package declaration-scope checks, Stage 03 typing,
// Stage 04 preparation with constant and `LayoutStorage` settlement (retrying
// per distinct target provider-profile cohort when target-varying providers
// block a constant or fixed-array extent), Stage 05 lowering, Stage 06 checking
// (`judge_publication`), and Stage 07 portable Psi publication — dropping all
// frontend tables at the Stage 05 cliff unless package review retains
// `PackageDeclarations`.

// This module stops at sealed portable `PublishedPsi`, per-deployment provider
// demand (`CompletedProductSource::publish_target_providers`), and materialized
// native bindings. Target-specific native ABI lowering and executable emission
// live in `psi-to-code`.

use crate::driver::judge_lowered_source;
use artifacts::compile_timings::source as stages;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

/// File aliases are meaningful only in the admitted author's import scope.
#[derive(Clone, Copy)]
pub struct ProductNames<'source> {
    pub sources: &'source crate::source_inputs::SourceMap,
    pub resolved: &'source symbol_resolved_trees::side_table::ResolvedSideTable,
}

impl ProductNames<'_> {
    pub fn resolve(
        self,
        author: source_text::SourceId,
        path: &str,
    ) -> Result<(Option<source_text::SourceId>, &str), &'static str> {
        let operand = semantic_vocabulary::SourceLocator::parse(path)
            .ok_or("invalid file-qualified operand")?;
        let Some(alias) = operand.alias else {
            return Ok((None, operand.declaration));
        };
        let member = operand.declaration;
        let author = self
            .sources
            .get(author)
            .and_then(|file| self.sources.rejoined_source_id(file))
            .ok_or("missing Build operand author")?;
        let mut targets =
            self.resolved
                .product_aliases
                .iter()
                .filter_map(|(importer, name, source)| {
                    (*importer == author
                        && name == alias
                        && self.sources.source_is_selected(*source))
                    .then_some(*source)
                });
        match (targets.next(), targets.next()) {
            (Some(source), None) => Ok((Some(source), member)),
            _ => Err("Product operand requires one admitted file alias"),
        }
    }
}

mod bindings;
mod calling_locations;
mod declaration_scope_checks;
mod dependency_reach;
mod entries;
mod execution;
mod judge_product_roster;
mod layout_demand;
pub(crate) mod member_identities;
mod native_supplies;
mod package_review;
mod package_selections;
pub(crate) mod policy;
mod preparation;
mod product_members;
mod provider_binding;
mod providers;
mod publication;
mod resolution;
mod root_selection;
#[cfg(test)]
mod tests;

use bindings::native_binding_declarations::{self, SideTableNativeBindingSelection};
pub use bindings::native_bindings::{
    NativeBindingInputs, PackageNativeBindings, SideTableNativeBuildSupply,
};
pub use bindings::native_export_data::{
    SideTableAdmittedNativeExportConstant, SideTablePrivateCallbackSlotBinding,
    materialize_exported_data_objects_from_side_tables,
    partition_root_and_callback_bindings_from_side_tables,
    validate_exported_data_const_from_side_tables,
};
pub(crate) use calling_locations::build_side_table_dependency_calls;
pub use entries::entry_contracts::{
    SideTableEntryContractSchema, select_program_entry_contract_from_side_tables,
};
pub use entries::entry_roots::SideTableRootBinding;
pub use entries::entry_shapes::{
    SideTableBoundCallableShape, SideTableParameterOccurrence,
    bound_program_entry_shapes_from_side_tables,
};
pub use entries::source_targets;
use execution::compile_product_for_extent_target;
pub use judge_product_roster::{
    SideTablePreparedProductRoster, prepare_roster_from_side_tables, program_roots_from_side_tables,
};
use native_supplies::materialize_target_native_bindings;
pub use package_review::PackageDeclarations;
pub use policy::behavior_exclusions::{
    SideTableAuthoredBehaviorExclusion, SideTableBehaviorExclusionKind,
    admit_from_side_tables as admit_behavior_exclusions_from_side_tables,
};
pub use policy::declaration_lookup::{
    SideTableAuthoredRootGrant, SideTableOpaqueRepresentationSelection, SideTableRootGrantSubject,
    collect_opaque_representations_from_side_tables, collect_product_root_grants_from_side_tables,
    collect_root_bindings_from_side_tables,
};
pub use policy::declarations::{
    SideTableAdmittedProductDeclarations,
    admit_from_side_tables as admit_product_declarations_from_side_tables,
};
pub use policy::layout_scopes::{
    SideTableClaimedNativeRoot, SideTableFixedLayoutTargetScope,
    layout_target_scopes_from_side_tables,
};
use policy::product_policy::admit_product_policy_from_side_tables;
pub use policy::product_policy::{
    SideTableAdmittedNativeExportMachine, SideTableAdmittedProductPolicy,
};
pub use policy::retained_application::rejoin_retained_application_graph_from_side_tables;
pub use preparation::SideTablePreparedProduct;
pub use preparation::prepare_product_from_side_tables;
use prepared_typed_trees_to_lowered_program::side_table_lowering::LoweredRequirement;
pub use product_members::CheckedProductMember;
pub(super) use provider_binding::collect_user_providers;
pub use providers::provider_choices::{
    self, SideTablePreparedProviderChoices, prepare_provider_choices_from_side_tables,
};
pub use providers::provider_declarations::{
    self, SideTableProviderSelection, SideTableProviderSelectionIdentity,
    collect_product_provider_selections_from_side_tables,
    rejoin_provider_defaults_from_side_tables,
};
pub use providers::provider_requests::admit_product_provider_requests_from_side_tables;
pub use providers::provider_settlement::{
    SideTableChosenDefaultLayout, SideTableProviderWork, SideTableSupply,
    selected_supply_from_side_tables, settle_provider_work_from_side_tables,
};
use publication::contains_native_borrows;
use publication::portable_source;

pub(crate) use policy::declaration_lookup;
pub(crate) use policy::layout_scopes;
use policy::{declarations, retained_application};

/// Policy declarations and execution records returned by the Build.
#[derive(Clone, Default)]
pub struct ProductPolicyInputs<'a> {
    /// Package owning the executed Build source.
    pub activation_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Direct grants for Build files retained alongside the Product.
    pub activation_scope: Option<&'a declaration_scope::PackageDeclarationScope>,
    pub activation: Option<&'a source_admission::RetainedDeclaration>,
    pub declared: &'a [Arc<crate::declaration_selection::ProductDeclarationRequest>],
    pub executed: &'a [crate::declaration_selection::ExecutedProductSelection],
    pub native_bindings: &'a [crate::declaration_selection::ExecutedNativeBinding],
    pub native_exports: &'a [crate::declaration_selection::ExecutedNativeExport],
    pub exclusions: &'a [crate::declaration_selection::ExecutedEnumExclusion],
}

impl ProductPolicyInputs<'_> {}

#[derive(Clone)]
pub struct ProductSourceInputs<'a> {
    pub reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    /// Resource accounting from the Build that opened this Product, if any.
    pub build_accounting: Option<&'a crate::compile_time_invocations::SourceCompletionAccounting>,
    pub declaration_scope: Option<Arc<declaration_scope::PackageDeclarationScope>>,
    pub build_host: semantic_vocabulary::source_selections::ProductTarget,
    pub targets: &'a [crate::compile_product::source_targets::SourceTarget],
    /// Target deployments requested for output.
    pub realization_targets: &'a [&'a str],
    /// Targets whose calling contracts must be checked, including bound entries.
    pub calling_targets: &'a [&'a str],
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Program entry bindings from the Build or default entry.
    pub root_binding_requests: &'a [crate::declaration_selection::ProductEntryBinding],
    pub policy: ProductPolicyInputs<'a>,
    /// Verified default provider selections from dependency Builds.
    pub default_provider_selections: &'a [retained_product_selections::RetainedProviderSelection],
    pub native_bindings: NativeBindingInputs<'a>,
    pub optimizations: optimization::PsiOptimizationSelections,
    pub proof_index_expansion_terms: u64,
    pub automatic_discharge: crate::AutomaticDischargeMode,
}

struct LoweredExport {
    declaration_path: String,
    target: semantic_vocabulary::source_selections::ProductTarget,
    machine: semantic_vocabulary::MachineId,
}

/// End-to-end zero-`TypedTrees` Product compilation result combining
/// Product preparation (`prepare_product_from_side_tables`) with Stage 05/06/07
/// checking, a source-free [`checked_program_to_psi::AcceptedTerminalSummary`],
/// settled provider work, checked runtime permission declarations, published
/// behavior exclusions, and a sealed portable [`crate::PublishedPsi`].
pub struct SideTableCompiledProduct {
    /// Checked test entries in registration order, empty for ordinary products.
    pub test_entries: Vec<semantic_vocabulary::MachineId>,
    reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub prepared: SideTablePreparedProduct,
    exports: Vec<LoweredExport>,
    lowered_requirements: Vec<LoweredRequirement>,
    native_supplies: Vec<CompletedNativeSupply>,
    pub provider_work: Vec<(String, SideTableProviderWork)>,
    pub runtime_declarations: crate::RuntimePermissionDeclarations,
    pub behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub summary: checked_program_to_psi::AcceptedTerminalSummary,
    pub publication: crate::driver::judge_lowered_source::SourcePublication,
    pub psi: crate::PublishedPsi,
    pub advisories: Vec<Diagnostic>,
    pub stats: crate::driver::frontend_stats::FrontendStageStats,
}

/// Review keeps the prepared declaration inventory and the same accepted
/// Product used to seal target-specific demand. No second source pass runs.
pub struct ReviewedProduct {
    // Checked declarations retained for package inventory only. These rows
    // cannot materialize a native binding for the selected deployment.
    other_target_declarations: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub prepared: SideTablePreparedProduct,
    pub psi: crate::PublishedPsi,
    pub summary: Arc<checked_program_to_psi::AcceptedTerminalSummary>,
    completed: CompletedProductSource,
    subject: semantic_vocabulary::PackageKeyIdentity,
}

impl ReviewedProduct {
    pub fn declared_only_for_other_targets(
        &self,
        target: &str,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> bool {
        matches!(self.completed.deployments.as_slice(), [selected] if selected == target)
            && self
                .other_target_declarations
                .binary_search(&boundary)
                .is_ok()
    }
    pub fn ready_for_portable_source(&self, source: &crate::StageSource<'_>) -> bool {
        portable_source(&self.psi, self.unsafe_services(), source)
    }

    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        contains_native_borrows(&self.psi)
    }

    pub fn unsafe_services(&self) -> &semantic_vocabulary::dependency_reach::UnsafeServices {
        &self.completed.unsafe_services
    }

    pub fn runtime_declarations(&self) -> &crate::RuntimePermissionDeclarations {
        &self.completed.runtime_declarations
    }

    /// Materializes this reviewed Product's checked Build native bindings for
    /// `target`, anchored to the published module's canonical boundary identities.
    pub fn target_native_bindings(
        &self,
        target: &str,
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
        materialize_target_native_bindings(
            self.psi.semantic_module(),
            &self.completed.native_supplies,
            target,
        )
    }

    pub fn deployment(
        &self,
        target: &str,
    ) -> Result<Option<crate::PublishedTargetProgram>, Vec<Diagnostic>> {
        if self.completed.deployments.is_empty() {
            // Standalone sources have no Build-selected deployment.
            return Ok(None);
        }
        crate::driver::published_target(
            Arc::clone(&self.psi),
            &self.completed,
            target,
            Some(self.subject),
        )
        .map(Some)
    }
}

pub(super) fn admit_side_table_services(
    summary: &checked_program_to_psi::AcceptedTerminalSummary,
    product: &ProductSourceInputs<'_>,
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    let unsafe_services = summary.unsafe_services()?;
    let enabled = product.reach_policy.enabled_unsafe_for(product.subject);
    for (_, atom) in unsafe_services.iter() {
        if let Some(required) = atom
            && !enabled.contains(*required)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "side-table Product uses unsafe atom `{}` without Build admission",
                    required.name()
                ))
                .with_refusal_kind(DriverRefusalKind::CompilerOrchestrationFailed),
            ]);
        }
    }
    Ok(unsafe_services)
}

/// Compile a settled [`crate::StageSource`] end-to-end through
/// `prepare_product_from_side_tables` -> Stage 03/04 side-tables -> Stage 05
/// lowering -> Stage 06 checking -> Stage 07 [`checked_program_to_psi::AcceptedTerminalSummary`]
/// and sealed portable [`crate::PublishedPsi`], with zero `TypedTrees`.
pub fn compile_product_via_side_tables(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product_via_side_tables_with_entry(source, activation, None, declaration_usage, timings)
}

/// Compile a settled [`crate::StageSource`] with pre-verified upstream Section 6 `.psi`
/// [`symbol_resolved_trees::side_table::ImportedInterfaceSummary`] records indexed directly
/// into Stage 02 in O(interface size) without lexing, parsing, or checking upstream bodies.
pub fn compile_product_via_side_tables_with_imported_interfaces(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product_for_extent_target(
        source,
        activation,
        None,
        declaration_usage,
        timings,
        None,
        &[],
        None,
        imported_interfaces,
    )
}

pub(crate) fn compile_product_via_side_tables_with_entry(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product(
        source,
        activation,
        explicit_entry_machine,
        declaration_usage,
        timings,
        None,
        &[],
    )
}

/// Resolve each test against its own ProgramEntry slot, then lower their union.
/// The first registration also supplies the product's primary entry contract.
pub fn compile_test_cohort(
    source: &crate::StageSource<'_>,
    bindings: &[crate::registered_tests::TestBinding],
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let activation = source
        .product
        .policy
        .activation
        .is_some()
        .then_some(symbol_resolved_trees::side_table::SymbolId::ROOT);
    compile_product(source, activation, None, None, timings, None, bindings)
}

pub fn compile_product_for_review(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<(ReviewedProduct, PackageDeclarations), Vec<Diagnostic>> {
    let mut declarations = None;
    let product = compile_product(
        source,
        None,
        None,
        None,
        timings,
        Some(&mut declarations),
        &[],
    )?;
    let declarations = declarations.ok_or_else(|| {
        vec![Diagnostic::error(
            "checked Product lacks its package review declarations",
        )]
    })?;
    let prepared = product.prepared.clone();
    let psi = Arc::clone(&product.psi);
    let mut completed = CompletedProductSource::from_side_table_compiled(
        product,
        &source.parsed.files,
        &source.product,
        true,
    )?;
    let subject = source.product.subject.ok_or_else(|| {
        vec![Diagnostic::error(
            "package review requires a named source subject",
        )]
    })?;
    let mut other_target_declarations = Vec::new();
    if let [target] = completed.deployments.as_slice() {
        let mut active = Vec::new();
        for row in &completed.native_supplies {
            let selection = &row.supply.selection;
            if selection.target.canonical_name() == target {
                active.extend_from_slice(&row.boundaries);
            } else if selection.supplier_package == subject {
                other_target_declarations.extend_from_slice(&row.boundaries);
            }
        }
        active.sort_unstable();
        other_target_declarations.sort_unstable();
        other_target_declarations.dedup();
        other_target_declarations.retain(|boundary| active.binary_search(boundary).is_err());
        completed.retain_package_review_bindings(subject, &target.clone())?;
    }
    let summary = completed.summary.clone().ok_or_else(|| {
        vec![Diagnostic::error(
            "package review lost its accepted program",
        )]
    })?;
    Ok((
        ReviewedProduct {
            other_target_declarations,
            subject,
            prepared,
            psi,
            summary,
            completed,
        },
        declarations,
    ))
}

fn compile_product(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product_for_extent_target(
        source,
        activation,
        explicit_entry_machine,
        declaration_usage,
        timings,
        review_declarations,
        test_bindings,
        None,
        &[],
    )
}

pub(crate) struct CompletedNativeSupply {
    pub(crate) supply: provider_choice_inputs::NativeBuildSupply,
    boundaries: Vec<semantic_vocabulary::BoundaryMachineId>,
}

pub(crate) struct CompletedProductSource {
    lowered_requirements: Vec<LoweredRequirement>,
    pub grants: Vec<symbols::root_grants::AuthoredRootGrant>,
    pub declarations: crate::compile_product::declarations::AdmittedProductDeclarations,
    #[cfg(test)]
    pub(crate) terminal_publication: Arc<judge_lowered_source::SourcePublication>,
    pub(crate) explicit_providers: Vec<provider_choice_inputs::ProviderSelection>,
    pub(crate) native_supplies: Vec<CompletedNativeSupply>,
    pub(crate) supplied_providers: Vec<(Option<String>, crate::SuppliedProviderDeclaration)>,
    pub(crate) runtime_declarations: crate::RuntimePermissionDeclarations,
    pub(crate) exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub(crate) deployments: Vec<String>,
    pub(crate) numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities>,
    pub(crate) reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub(crate) unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub(crate) review_package: bool,
    pub(crate) requires_dependency_check: bool,
    pub(crate) side_table_explicit_providers: Vec<SideTableProviderSelection>,
    exports: Vec<LoweredExport>,
    pub(crate) summary: Option<Arc<checked_program_to_psi::AcceptedTerminalSummary>>,
}

/// Selects the entry point for checking a Product.
#[derive(Clone, Copy)]
pub(crate) enum ProductEntry<'a> {
    BuildBindings,
    PackageReview,
    Inspection(&'a str),
}

#[doc(hidden)]
pub fn interpreted_provider_selection_parts(
    selections: &crate::InterpretedProviderSelections,
) -> (
    &[retained_product_selections::RetainedProviderSelection],
    &[retained_product_selections::RetainedProviderSelection],
) {
    (&selections.overrides, &selections.defaults)
}

#[doc(hidden)]
pub fn interpreted_provider_selections_from_parts(
    overrides: Vec<retained_product_selections::RetainedProviderSelection>,
    defaults: Vec<retained_product_selections::RetainedProviderSelection>,
) -> crate::InterpretedProviderSelections {
    crate::InterpretedProviderSelections {
        overrides,
        defaults,
    }
}

#[cfg(test)]
fn lowered_boundary(
    requirements: &[LoweredRequirement],
    requirement: prepared_typed_trees_to_lowered_program::side_table_lowering::BoundaryRequirement,
) -> Result<Option<semantic_vocabulary::BoundaryMachineId>, String> {
    let mut matches = requirements
        .iter()
        .filter(|row| row.requirement == requirement);
    let first = matches.next().map(|row| row.boundary);
    if matches.next().is_some() {
        return Err("Build native binding has competing exact boundary occurrences".into());
    }
    Ok(first)
}
