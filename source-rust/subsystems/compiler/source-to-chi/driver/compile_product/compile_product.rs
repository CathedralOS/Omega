// Orchestrates end-to-end Product compilation over frozen `SyntaxTrees` and
// Stage 02–04 additive side-tables (`compile_product_via_side_tables`,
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

use artifacts::compile_timings::source as stages;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

/// Sorted `(importer_source_id, alias) -> target_source_id` index over
/// `ResolvedSideTable::product_aliases` for O(log N) file-qualified lookups.
pub(crate) struct ProductAliasIndex<'source> {
    entries: Box<[((usize, &'source str), source_text::SourceId)]>,
}

impl<'source> ProductAliasIndex<'source> {
    pub(crate) fn new(
        sources: &crate::source_inputs::SourceMap,
        resolved: &'source symbol_resolved_trees::side_table::ResolvedSideTable,
    ) -> Self {
        let mut entries: Vec<((usize, &'source str), source_text::SourceId)> = resolved
            .product_aliases
            .iter()
            .filter(|(_, _, target)| sources.source_is_selected(*target))
            .map(|(importer, name, target)| ((importer.0, name.as_ref()), *target))
            .collect();
        entries.sort_unstable_by_key(|&(key, _)| key);
        Self {
            entries: entries.into_boxed_slice(),
        }
    }

    pub(crate) fn resolve_selected<'path>(
        &self,
        selected_author: source_text::SourceId,
        path: &'path str,
    ) -> Result<(Option<source_text::SourceId>, &'path str), &'static str> {
        let operand = semantic_vocabulary::SourceLocator::parse(path)
            .ok_or("invalid file-qualified operand")?;
        let Some(alias) = operand.alias else {
            return Ok((None, operand.declaration));
        };
        let target_key = (selected_author.0, alias);
        let start = self.entries.partition_point(|&(key, _)| key < target_key);
        let mut found = None;
        for &(key, target) in &self.entries[start..] {
            if key != target_key {
                break;
            }
            if found.replace(target).is_some() {
                return Err("Product operand requires one admitted file alias");
            }
        }
        match found {
            Some(source) => Ok((Some(source), operand.declaration)),
            None => Err("Product operand requires one admitted file alias"),
        }
    }
}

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
                        && name.as_ref() == alias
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
#[path = "dependencies/dependencies.rs"]
mod dependencies;
mod entries;
pub(crate) mod member_identities;
#[path = "pipeline/pipeline.rs"]
mod pipeline;
pub(crate) mod policy;
mod providers;
#[path = "selection/selection.rs"]
mod selection;
#[cfg(test)]
mod tests;

use dependencies::{declaration_scope_checks, dependency_calls, dependency_reach, layout_demand};
use pipeline::{execution, preparation, publication, resolution};
use providers::{native_supplies, provider_binding};
pub(crate) use selection::package_review;
use selection::{judge_product_roster, package_selections, product_members, root_selection};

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
pub(crate) use dependency_calls::build_side_table_dependency_calls;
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
pub use policy::declarations::wire_compatibility::WireProtocolReport;
pub use policy::declarations::{
    SideTableAdmittedProductDeclarations,
    admit_from_side_tables as admit_product_declarations_from_side_tables,
};
pub use policy::layout_scopes::{
    LayoutRoots, LayoutTargetScope, SideTableClaimedNativeRoot,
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
pub use product_members::{CheckedProductMember, RetainedProductMemberMount};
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
use publication::contains_native_borrows;

pub(crate) use policy::declaration_lookup;
pub(crate) use policy::layout_scopes;
use policy::{declarations, retained_application};

/// Policy declarations and execution records returned by the Build.
#[derive(Clone, Default)]
pub struct ProductPolicyInputs<'a> {
    /// Explicit distribution emission requests the captured core runtime as
    /// declaration roots, independently of any consuming package.
    pub include_core_runtime: bool,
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
    declaration_path: Box<str>,
    target: semantic_vocabulary::source_selections::ProductTarget,
    machine: semantic_vocabulary::MachineId,
}

/// End-to-end Product compilation result combining
/// Product preparation (`prepare_product_from_side_tables`) with Stage 05/06/07
/// checking, a source-free [`crate::publication::AcceptedTerminalSummary`],
/// checked runtime permission declarations, published
/// behavior exclusions, and a sealed portable [`crate::PublishedPsi`].
pub struct SideTableCompiledProduct {
    /// Checked test entries in registration order, empty for ordinary products.
    pub test_entries: Vec<semantic_vocabulary::MachineId>,
    reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub prepared: SideTablePreparedProduct,
    exports: Arc<[LoweredExport]>,
    lowered_requirements: Arc<[LoweredRequirement]>,
    native_supplies: Vec<CompletedNativeSupply>,
    pub runtime_declarations: crate::RuntimePermissionDeclarations,
    pub behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub summary: crate::publication::AcceptedTerminalSummary,
    pub psi: crate::PublishedPsi,
    /// Compacted shared signature and per-root assumption closures for
    /// Build-selected named mathematical exports, or `None` when none were
    /// selected.
    pub named_mathematical_exports:
        Option<Arc<terminal_check_tables::mathematics::CheckedNamedMathematicalExports>>,
    /// Post-Stage 06 directional wire compatibility report when at least one
    /// `Build::require_wire_compatibility` demand executed, or `None` when none
    /// executed.
    pub wire_protocol_report: Option<WireProtocolReport>,
    pub advisories: Vec<Diagnostic>,
    pub stats: crate::driver::frontend_stats::FrontendStageStats,
    // Verdicts already reached beside publication, one per calling target.
    // Empty when the caller did not ask for them or they had to wait.
    settled_admissions: Vec<(Box<str>, Result<(), Vec<Diagnostic>>)>,
    // Exact provider reach closures settled during dependency admission, handed
    // linearly to `Native 00 demand` to avoid recomputing the same fixpoint.
    settled_reaches: Vec<SettledTargetReach>,
}

/// Verified provider reach closure and reusable module analyses produced by
/// `Product/admit dependencies` for one target and canonical artifact identity.
pub struct SettledTargetReach {
    pub identity: terminal_psi::TerminalPsiIdentity,
    pub target: Box<str>,
    pub demand_roots: Vec<semantic_vocabulary::MachineId>,
    pub selected_requirements: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub selected_covered_by_entries: bool,
    pub numeric_support: Option<language_core::float_operations::NumericTargetCapabilities>,
    pub closed: psi_provider_selections::logical_reach::ClosedLogicalProviderReach,
    analyses: std::sync::Mutex<Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>>,
}

impl SettledTargetReach {
    pub fn take_analyses(
        &self,
    ) -> Option<terminal_semantics::module_analyses::ReusableModuleAnalyses> {
        self.analyses.lock().ok().and_then(|mut guard| guard.take())
    }
}

/// When a compiled Product decides each calling target's dependency reach.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DependencyAdmission {
    /// Decide beside publication; the caller asks for these verdicts next.
    /// `retain_reaches` keeps verified closures/analyses for `Native 00 demand`
    /// while `--emit-psi` and `--check` release them immediately.
    BesidePublication { retain_reaches: bool },
    /// Decide only when the caller asks.
    OnRequest,
}

/// Review keeps the prepared declaration inventory and the same accepted
/// Product used to seal target-specific demand. No second source pass runs.
pub struct ReviewedProduct {
    // Checked declarations retained for package inventory only. These rows
    // cannot materialize a native binding for the selected deployment.
    other_target_declarations: Arc<[semantic_vocabulary::BoundaryMachineId]>,
    pub prepared: SideTablePreparedProduct,
    pub psi: crate::PublishedPsi,
    pub summary: Arc<crate::publication::AcceptedTerminalSummary>,
    completed: CompletedProductSource,
    subject: semantic_vocabulary::PackageKeyIdentity,
}

impl ReviewedProduct {
    /// Exclusions constrain the selected executable. Package review must
    /// account for every authored choice in that deployment's publication.
    pub fn retains_behavior_exclusions(&self, target: &str) -> bool {
        let authored = &self.prepared.policy.exclusions;
        let published = &self.completed.exclusions;
        authored.len() == published.len()
            && (authored.is_empty()
                || self
                    .completed
                    .deployments
                    .iter()
                    .any(|selected| selected.as_ref() == target))
            && authored.iter().zip(published).all(|(request, retained)| {
                publication::publish_side_table_behavior_exclusion(request) == *retained
            })
    }

    pub fn declared_only_for_other_targets(
        &self,
        target: &str,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> bool {
        matches!(self.completed.deployments.as_slice(), [selected] if selected.as_ref() == target)
            && self
                .other_target_declarations
                .binary_search(&boundary)
                .is_ok()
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

    pub fn wire_protocol_report(&self) -> Option<&WireProtocolReport> {
        self.completed.wire_protocol_report.as_ref()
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

    /// Materializes the checked Build native bindings owned by this reviewed
    /// package for `target`, preserving sealed function-field service commitments
    /// and canonical requirement identities for lockfile persistence.
    pub fn package_owned_native_bindings(
        &self,
        target: &str,
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
        let module = self.psi.semantic_module();
        let mut bindings = Vec::new();
        let mut emitted_boundaries: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            build_model::receipts::NativeBindingMaterialization,
        )> = Vec::new();
        for row in self.completed.native_supplies.iter().filter(|row| {
            row.supply.selection.target.canonical_name() == target
                && row.supply.selection.supplier_package == self.subject
        }) {
            if row.boundaries.is_empty() {
                bindings.push(row.supply.materialization());
                continue;
            }
            for &boundary in &row.boundaries {
                let label = module
                    .boundary_machine(boundary)
                    .and_then(|header| module.identities.text(header.identity))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing checked native requirement identity")
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?;
                let mut binding = row.supply.materialization();
                binding.requirement_identity = Box::from(label);
                if let Some((_, previous)) = emitted_boundaries
                    .iter()
                    .find(|(existing, _)| *existing == boundary)
                    && previous.target == binding.target
                    && previous.locator == binding.locator
                {
                    continue;
                }
                bindings.push(binding.clone());
                emitted_boundaries.push((boundary, binding));
            }
        }
        Ok(bindings)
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

/// Compile a settled [`crate::StageSource`] end-to-end through
/// `prepare_product_from_side_tables` -> Stage 03/04 side-tables -> Stage 05
/// lowering -> Stage 06 checking -> Stage 07 [`crate::publication::AcceptedTerminalSummary`]
/// and sealed portable [`crate::PublishedPsi`].
pub fn compile_product_via_side_tables(
    source: &crate::StageSource<'_>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    // Keep source/name metadata on direct `compile_product_via_side_tables`
    // callers such as `rewrite_analysis::analyze_source_rewrites`.
    compile_product_for_extent_target(
        source,
        None,
        ProductEntry::BuildBindings,
        declaration_usage,
        timings,
        None,
        &[],
        None,
        DependencyAdmission::BesidePublication {
            retain_reaches: true,
        },
        false,
    )
}

/// Compile a settled [`crate::StageSource`] through the side-table Product
/// pipeline with an optional [`crate::ProofSession`] (e.g. verified shipped
/// stdlib `.psi` proof ledgers or explicit stdlib emission).
pub fn compile_product_via_side_tables_with_proof_session(
    source: &crate::StageSource<'_>,
    proof_session: Option<&crate::ProofSession>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let entry = match proof_session {
        Some(session) => ProductEntry::EmitPsi(session),
        None => ProductEntry::BuildBindings,
    };
    compile_product(
        source,
        entry,
        declaration_usage,
        timings,
        None,
        &[],
        DependencyAdmission::BesidePublication {
            retain_reaches: true,
        },
    )
}

/// Owned variant that releases `source.parsed.syntax` directly into Stage 02
/// on single-target compilations so parsed syntax trees do not remain resident
/// across Stages 05–07.
pub(crate) fn compile_product_via_side_tables_with_proof_session_mut(
    source: &mut crate::StageSource<'_>,
    proof_session: Option<&crate::ProofSession>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let entry = ProductEntry::Deployment(proof_session);
    let mut syntax =
        Arc::get_mut(&mut source.parsed).map(|parsed| std::mem::take(&mut parsed.syntax));
    let result = compile_product_for_extent_target(
        source,
        syntax.as_mut(),
        entry,
        declaration_usage,
        timings,
        None,
        &[],
        None,
        DependencyAdmission::BesidePublication {
            retain_reaches: true,
        },
        true,
    );
    if let (Some(parsed), Some(syntax)) = (Arc::get_mut(&mut source.parsed), syntax) {
        parsed.syntax = syntax;
    }
    result
}

pub(crate) fn compile_product_via_side_tables_with_entry_mut(
    source: &mut crate::StageSource<'_>,
    entry: ProductEntry<'_>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let mut syntax =
        Arc::get_mut(&mut source.parsed).map(|parsed| std::mem::take(&mut parsed.syntax));
    let compact_remainder = !matches!(
        entry,
        ProductEntry::Inspection(_) | ProductEntry::BuildBindingsWithOrigins
    );
    let result = compile_product_for_extent_target(
        source,
        syntax.as_mut(),
        entry,
        declaration_usage,
        timings,
        None,
        &[],
        None,
        DependencyAdmission::BesidePublication {
            retain_reaches: false,
        },
        compact_remainder,
    );
    if let (Some(parsed), Some(syntax)) = (Arc::get_mut(&mut source.parsed), syntax) {
        parsed.syntax = syntax;
    }
    result
}

/// Resolve each test against its own ProgramEntry slot, then lower their union.
/// The first registration also supplies the product's primary entry contract.
pub fn compile_test_cohort(
    source: &crate::StageSource<'_>,
    bindings: &[crate::registered_tests::TestBinding],
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product(
        source,
        ProductEntry::BuildBindings,
        None,
        timings,
        None,
        bindings,
        DependencyAdmission::BesidePublication {
            retain_reaches: true,
        },
    )
}

pub fn compile_product_for_review(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<(ReviewedProduct, PackageDeclarations), Vec<Diagnostic>> {
    let mut declarations = None;
    let product = compile_product(
        source,
        ProductEntry::BuildBindings,
        None,
        timings,
        Some(&mut declarations),
        &[],
        DependencyAdmission::OnRequest,
    )?;
    let declarations = declarations.ok_or_else(|| {
        vec![Diagnostic::error(
            "checked Product lacks its package review declarations",
        )]
    })?;
    let prepared = product.prepared.clone();
    let psi = Arc::clone(&product.psi);
    let mut completed =
        CompletedProductSource::from_side_table_compiled(product, &source.product, true);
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
            if selection.target.canonical_name() == target.as_ref() {
                active.extend_from_slice(&row.boundaries);
            } else if selection.supplier_package == subject {
                other_target_declarations.extend_from_slice(&row.boundaries);
            }
        }
        active.sort_unstable();
        other_target_declarations.sort_unstable();
        other_target_declarations.dedup();
        other_target_declarations.retain(|boundary| active.binary_search(boundary).is_err());
        let target = target.clone();
        completed.retain_package_review_bindings(subject, &target)?;
    }
    let summary = Arc::clone(&completed.summary);
    Ok((
        ReviewedProduct {
            other_target_declarations: Arc::from(other_target_declarations),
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
    entry: ProductEntry<'_>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
    admission: DependencyAdmission,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let compact_remainder = !matches!(
        entry,
        ProductEntry::Inspection(_) | ProductEntry::BuildBindingsWithOrigins
    );
    compile_product_for_extent_target(
        source,
        None,
        entry,
        declaration_usage,
        timings,
        review_declarations,
        test_bindings,
        None,
        admission,
        compact_remainder,
    )
}

pub(crate) struct CompletedNativeSupply {
    pub(crate) supply: provider_choice_inputs::NativeBuildSupply,
    boundaries: Vec<semantic_vocabulary::BoundaryMachineId>,
}

pub(crate) struct CompletedProductSource {
    lowered_requirements: Arc<[LoweredRequirement]>,
    pub(crate) native_supplies: Vec<CompletedNativeSupply>,
    pub(crate) runtime_declarations: crate::RuntimePermissionDeclarations,
    pub(crate) exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub(crate) deployments: Vec<Box<str>>,
    pub(crate) numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities>,
    pub(crate) reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub(crate) unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub(crate) review_package: bool,
    pub(crate) requires_dependency_check: bool,
    pub(crate) explicit_providers: Vec<SideTableProviderSelection>,
    exports: Arc<[LoweredExport]>,
    settled_admissions: Vec<(Box<str>, Result<(), Vec<Diagnostic>>)>,
    pub(crate) wire_protocol_report: Option<WireProtocolReport>,
    pub(crate) summary: Arc<crate::publication::AcceptedTerminalSummary>,
}

std::thread_local! {
    static WIRE_PROTOCOL_REPORT_CAPTURE: std::cell::RefCell<
        Option<Option<WireProtocolReport>>,
    > = const { std::cell::RefCell::new(None) };
}

pub(crate) fn record_wire_protocol_report(report: &WireProtocolReport) {
    WIRE_PROTOCOL_REPORT_CAPTURE.with(|slot| {
        if let Some(captured) = slot.borrow_mut().as_mut() {
            *captured = Some(report.clone());
        }
    });
}

/// Captures any post-Stage 06 [`WireProtocolReport`] evaluated during `work`,
/// preserving the report even when unmet wire-compatibility demands return
/// `Err(refusals)` before a [`SideTableCompiledProduct`] is constructed.
pub fn capture_wire_protocol_report<T>(
    work: impl FnOnce() -> T,
) -> (T, Option<WireProtocolReport>) {
    struct CaptureGuard {
        previous: Option<Option<WireProtocolReport>>,
    }

    impl Drop for CaptureGuard {
        fn drop(&mut self) {
            WIRE_PROTOCOL_REPORT_CAPTURE.with(|slot| {
                *slot.borrow_mut() = self.previous.take();
            });
        }
    }

    let previous = WIRE_PROTOCOL_REPORT_CAPTURE.with(|slot| slot.borrow_mut().replace(None));
    let guard = CaptureGuard { previous };
    let output = work();
    let captured =
        WIRE_PROTOCOL_REPORT_CAPTURE.with(|slot| slot.borrow_mut().as_mut().and_then(Option::take));
    drop(guard);
    (output, captured)
}

/// Selects the entry point for checking a Product.
#[derive(Clone, Copy)]
pub(crate) enum ProductEntry<'a> {
    EmitPsi(&'a crate::ProofSession),
    Deployment(Option<&'a crate::ProofSession>),
    BuildBindings,
    BuildBindingsWithOrigins,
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
