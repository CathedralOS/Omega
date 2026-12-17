//! Compile a Product's source worklist before native codegen.
//! Handles layout retries and provider closure internally; retries restart from
//! the unprepared `TypedTrees` so demand stays lazy and per-target.

use crate::driver::judge_lowered_source;
use artifacts::compile_timings::source as stages;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

mod bindings;
mod entries;
mod judge_product_roster;
mod member_identities;
mod package_selections;
pub(crate) mod policy;
mod product_members;
mod providers;

pub use bindings::native_binding_declarations::{
    self, SideTableNativeBindingSelection, collect_captured_from_side_tables,
    collect_native_bindings_from_side_tables,
};
pub use bindings::native_bindings::{
    NativeBindingInputs, PackageNativeBindings, SideTableNativeBuildSupply,
};
pub use bindings::native_export_data::{
    SideTableAdmittedNativeExportConstant, SideTablePrivateCallbackSlotBinding,
    partition_root_and_callback_bindings_from_side_tables,
    validate_exported_data_const_from_side_tables,
};
pub use entries::entry_contracts::{
    SideTableEntryContractSchema, select_program_entry_contract_from_side_tables,
};
pub use entries::entry_roots::SideTableRootBinding;
pub use entries::entry_shapes::{
    SideTableBoundCallableShape, SideTableParameterOccurrence,
    bound_program_entry_shapes_from_side_tables,
};
pub use entries::source_targets;
pub use judge_product_roster::{
    SideTablePreparedProductRoster, prepare_roster_from_side_tables, program_roots_from_side_tables,
};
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
pub use policy::product_policy::{
    SideTableAdmittedNativeExportMachine, SideTableAdmittedProductPolicy,
    admit_product_policy_from_side_tables,
};
pub use policy::retained_application::rejoin_retained_application_graph_from_side_tables;
pub use product_members::CheckedProductMember;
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

pub(crate) use policy::declaration_lookup;
pub(crate) use policy::layout_scopes;
use policy::{declarations, retained_application};

/// Policy declarations and execution records returned by the Build.
#[derive(Clone, Default)]
pub struct ProductPolicyInputs<'a> {
    /// Package owning the executed Build source.
    pub activation_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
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

/// End-to-end Product front-end preparation result assembled entirely from
/// frozen `SyntaxTrees` + Stage 02 `ResolvedSideTable` + `SourceMap`, with
/// zero `TypedTrees` dependency.
#[derive(Debug, Clone)]
pub struct SideTablePreparedProduct {
    pub policy: SideTableAdmittedProductPolicy,
    pub native_supplies: Vec<SideTableNativeBuildSupply>,
    pub providers: Vec<SideTableProviderSelection>,
    pub default_providers: Vec<SideTableProviderSelection>,
    pub root_bindings: Vec<SideTableRootBinding>,
    pub callback_bindings: Vec<SideTablePrivateCallbackSlotBinding>,
    pub roster: SideTablePreparedProductRoster,
}

/// End-to-end zero-`TypedTrees` Product preparation pipeline composing policy
/// admission, provider selection & defaults rejoining, native supply resolution,
/// root & callback binding partitioning, entry shape projection, and layout
/// target scope planning directly over frozen `SyntaxTrees` + `ResolvedSideTable`.
pub fn prepare_product_from_side_tables(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    inputs: &ProductSourceInputs<'_>,
) -> Result<SideTablePreparedProduct, Vec<Diagnostic>> {
    let policy = admit_product_policy_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        inputs.subject,
        &inputs.policy,
    )?;
    let providers = admit_product_provider_requests_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        inputs.policy.declared,
        inputs.policy.executed,
    )?;
    let defaults = inputs
        .default_provider_selections
        .iter()
        .filter(|choice| {
            choice.target.is_none_or(|target| {
                inputs.realization_targets.is_empty()
                    || inputs
                        .realization_targets
                        .contains(&target.canonical_name())
            }) && choice.subject.declarations().any(|subject| {
                sources.selected_files().any(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                        && file.path == subject.source().path
                })
            })
        })
        .cloned()
        .collect::<Vec<_>>();
    let default_providers = rejoin_provider_defaults_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &defaults,
    )?;
    let native_supplies = inputs.native_bindings.resolve_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        policy.native_bindings.clone(),
    )?;
    let allow_private_callback_slots = !inputs.policy.native_exports.is_empty();
    let (program_entry_requests, callback_bindings) =
        partition_root_and_callback_bindings_from_side_tables(
            syntax,
            dense_index,
            resolved,
            sources,
            inputs.root_binding_requests,
            inputs.targets,
            allow_private_callback_slots,
        )?;
    let root_bindings = collect_root_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &program_entry_requests,
    )?;
    let primary_target = inputs.realization_targets.first().copied();
    let roster = prepare_roster_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &root_bindings,
        &providers,
        &default_providers,
        &native_supplies,
        inputs.subject,
        inputs.targets,
        inputs.calling_targets,
        primary_target,
    )?;
    Ok(SideTablePreparedProduct {
        policy,
        native_supplies,
        providers,
        default_providers,
        root_bindings,
        callback_bindings,
        roster,
    })
}

/// End-to-end zero-`TypedTrees` Product compilation result combining
/// Product preparation (`prepare_product_from_side_tables`) with Stage 05/06/07
/// checking, a source-free [`checked_program_to_psi::AcceptedTerminalSummary`],
/// settled provider work, checked runtime permission declarations, published
/// behavior exclusions, and a sealed portable [`crate::PublishedPsi`].
pub struct SideTableCompiledProduct {
    pub prepared: SideTablePreparedProduct,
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

impl SideTableCompiledProduct {
    /// External providers and cross-package unsafe calls need deployment admission.
    pub fn ready_for_portable_source(&self, source: &crate::StageSource<'_>) -> bool {
        portable_source(&self.psi, &self.unsafe_services, source)
    }

    /// Returns `true` when any lowered machine in `self.psi` contains an
    /// `Unsafe` native-borrow operation that requires `SourceBuild` custody
    /// during native emission.
    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        contains_native_borrows(&self.psi)
    }
}

fn portable_source(
    psi: &crate::PublishedPsi,
    unsafe_services: &semantic_vocabulary::dependency_reach::UnsafeServices,
    source: &crate::StageSource<'_>,
) -> bool {
    psi.semantic_module()
        .interfaces
        .external_providers
        .is_empty()
        && (source.product.reach_policy.edges.is_empty()
            || unsafe_services.iter().all(|(_, atom)| atom.is_none()))
}
fn contains_native_borrows(psi: &crate::PublishedPsi) -> bool {
    let module = psi.semantic_module();
    module.machines.iter().any(|machine| {
        machine.operations().any(|operation| {
            !matches!(
                terminal_semantics::storage::native_borrows::required_authority(module, operation),
                Ok(None)
            )
        })
    })
}

/// Review keeps the prepared declaration inventory and the same accepted
/// Product used to seal target-specific demand. No second source pass runs.
pub struct ReviewedProduct {
    pub prepared: SideTablePreparedProduct,
    pub psi: crate::PublishedPsi,
    pub summary: Arc<checked_program_to_psi::AcceptedTerminalSummary>,
    completed: CompletedProductSource,
    subject: semantic_vocabulary::PackageKeyIdentity,
}

impl ReviewedProduct {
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

fn publish_side_table_behavior_exclusion(
    exclusion: &SideTableAuthoredBehaviorExclusion,
) -> build_model::behavior_exclusions::PublishedBehaviorExclusion {
    let kind = match &exclusion.kind {
        SideTableBehaviorExclusionKind::CrashCause(cause) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::CrashCause(*cause)
        }
        SideTableBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::PhysicalAuthorityClass(
                *class,
            )
        }
        SideTableBehaviorExclusionKind::Service { display_name, .. } => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::Service(
                display_name.clone(),
            )
        }
    };
    build_model::behavior_exclusions::PublishedBehaviorExclusion {
        kind,
        source_span: exclusion.source_span,
    }
}

fn authored_root_grant_from_side_table(
    grant: &SideTableAuthoredRootGrant,
    sources: &crate::source_inputs::SourceMap,
) -> (
    symbols::root_grants::AuthoredRootGrant,
    Option<semantic_vocabulary::PackageKeyIdentity>,
) {
    let package = sources
        .get(grant.source_span.source_id)
        .and_then(|file| file.package_identity);
    let (selector, subject) = match &grant.subject {
        SideTableRootGrantSubject::Provider { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::Provider {
                declaration: path.clone(),
                application: None,
            },
        ),
        SideTableRootGrantSubject::BoundaryRequirement { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::BoundaryRequirement {
                declaration: path.clone(),
                callable: path.clone(),
            },
        ),
        SideTableRootGrantSubject::AcceptedMachine { symbol, path } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::AcceptedMachine {
                declaration: path.clone(),
                machine: symbols::SymbolHandle::from_parts(symbol.raw(), 1),
            },
        ),
    };
    (
        symbols::root_grants::AuthoredRootGrant {
            selector,
            subject,
            subject_package: package,
            selecting_machine: symbols::SymbolHandle::from_parts(grant.selecting_machine.raw(), 1),
            source_span: grant.source_span,
            selected_targets: Vec::new(),
        },
        package,
    )
}

fn settle_compiled_product_provider_work(
    prepared: &SideTablePreparedProduct,
    product: &ProductSourceInputs<'_>,
) -> Vec<(String, SideTableProviderWork)> {
    let mut required_slots: Vec<symbol_resolved_trees::side_table::SymbolId> = prepared
        .providers
        .iter()
        .chain(prepared.default_providers.iter())
        .map(|selection| selection.subject.symbol)
        .collect();
    required_slots.sort_unstable();
    required_slots.dedup();

    let mut targets: Vec<&str> = product
        .realization_targets
        .iter()
        .chain(product.calling_targets.iter())
        .copied()
        .collect();
    targets.sort_unstable();
    targets.dedup();

    targets
        .into_iter()
        .map(|target| {
            let work = settle_provider_work_from_side_tables(
                &required_slots,
                &[],
                &prepared.providers,
                &prepared.default_providers,
                &[],
                target,
            );
            (target.to_owned(), work)
        })
        .collect()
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
    )
}

/// Package review needs the exact declaration bindings used during lowering,
/// including declarations with no executable body. Keep them only for review.
pub struct PackageDeclarations {
    pub syntax: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub bodies: Vec<(u32, semantic_vocabulary::MachineId)>,
}

impl PackageDeclarations {
    pub fn is_representation_trait(
        &self,
        files: &crate::source_inputs::SourceMap,
        schema: &syntax_trees::item::TraitDefinition,
    ) -> bool {
        use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};
        files
            .file_at(schema.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .and_then(source_symbol_table::source_symbols::recognize_bundled_core_file)
            .and_then(|file| {
                CoreVocabularyCatalog::classify_bundled(file, schema.name.as_str(&self.syntax.ast))
            })
            == Some(CoreVocabulary::OpaqueRepresentation)
    }
    pub fn signature_type(
        &self,
        files: &crate::source_inputs::SourceMap,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Result<String, String> {
        member_identities::review_type(&self.syntax, files, reference)
    }
}

pub fn compile_product_for_review(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<(ReviewedProduct, PackageDeclarations), Vec<Diagnostic>> {
    let mut declarations = None;
    let product = compile_product(source, None, None, None, timings, Some(&mut declarations))?;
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
    if let [target] = completed.deployments.as_slice() {
        completed.retain_package_review_bindings(subject, &target.clone())?;
    }
    let summary = completed.summary.clone().ok_or_else(|| {
        vec![Diagnostic::error(
            "package review lost its accepted program",
        )]
    })?;
    Ok((
        ReviewedProduct {
            subject,
            prepared,
            psi,
            summary,
            completed,
        },
        declarations,
    ))
}

fn in_contract(ast: &syntax_trees::SyntaxTrees, span: source_text::SourceSpan) -> bool {
    use syntax_trees::item::{Item, ProofFact};
    ast.root_items().any(|item| {
        let Item::Machine(machine) = item else {
            return false;
        };
        ast.items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(
                ast.items
                    .state_handles(machine.states)
                    .iter()
                    .flat_map(|&handle| {
                        ast.items
                            .capability_contracts(ast.items.state(handle).contracts)
                    }),
            )
            .flat_map(|clause| ast.items.proof_facts(clause.facts))
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                let clause = ast.expressions.source_span(*expression);
                clause.source_id == span.source_id
                    && clause.span.start <= span.span.start
                    && span.span.end <= clause.span.end
            })
    })
}

fn compile_product(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    use std::time::Instant;

    let started = Instant::now();
    let request = crate::driver::side_table_pipeline::side_table_request_from_stage_source(
        &source.parsed,
        &source.product,
        explicit_entry_machine,
        timings,
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let entry_specialization = request.entry_specialization;
    let entry_machine_name = request.entry_machine_name.clone();
    let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();

    let resolved = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution)
    });
    stats.record_syntax(&resolved.ast);
    stats.record_resolved_side_table(&resolved.side_table);
    if !resolved.is_ok() {
        return Err(resolved
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }

    validate_side_table_declaration_scope(
        &resolved,
        &source.parsed.files,
        source.product.declaration_scope.as_deref(),
    )?;

    let activation = match (activation, source.product.policy.activation) {
        (Some(symbol), _) => Some(symbol),
        (None, None) => None,
        (None, Some(retained)) => {
            let files = &source.parsed.files;
            // Acquisition can assign a package owner and reindex an anonymous
            // Build. Require the same capture and a unique selected owner.
            let rejoined = files.rejoined_source_id(retained.source()).or_else(|| {
                let owner = source.product.subject?;
                let mut captures = files.selected_files().filter(|file| {
                    file.package_identity == Some(owner)
                        && file.continues_capture_of(retained.source())
                });
                let candidate = captures.next()?;
                captures.next().is_none().then_some(candidate.source_id)
            });
            let Some(source_id) = rejoined else {
                return Err(vec![Diagnostic::error(
                    "retained declaration is absent or changed in the admitted source context",
                )]);
            };
            let target_span = retained.span();
            let found = resolved
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|handle| {
                    let syntax_trees::item::Item::Machine(machine) = resolved.ast.root_item(handle)
                    else {
                        return None;
                    };
                    let span = machine.name.source_span();
                    if span.source_id == source_id
                        && span.span.start == target_span.start
                        && span.span.end == target_span.end
                    {
                        resolved
                            .side_table
                            .item_symbol(&resolved.dense_index, handle)
                    } else {
                        None
                    }
                });
            if found.is_none() {
                return Err(vec![Diagnostic::error(
                    "retained declaration is absent or changed in the admitted source context",
                )]);
            }
            found
        }
    };

    let prepared_product = timings.record_scope(stages::ADMIT_POLICY, |_| {
        prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &source.parsed.files,
            activation,
            &source.product,
        )
    })?;

    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    stats.record_typed_side_table(&typed.typed);
    if !typed.is_ok() {
        let mut diagnostics = typed.typing_diagnostics();
        if review_declarations.is_some() {
            for (diagnostic, refusal) in diagnostics.iter_mut().zip(typed.refusals()) {
                if refusal.kind == typed_trees::side_table::TypeRefusalKind::TypeMismatch
                    && in_contract(&typed.ast, refusal.span)
                {
                    *diagnostic = Diagnostic::error("clause operand types differ")
                        .with_source_span(refusal.span);
                }
            }
        }
        return Err(diagnostics);
    }

    // Stage 04 can close a provider-dependent constant only if every
    // realized target selects the same implementation. Keep target-varying
    // choices in the existing per-target supply work below.
    let mut extent_providers = Vec::new();
    let selections = || {
        prepared_product
            .providers
            .iter()
            .chain(&prepared_product.default_providers)
    };
    let targets = source.product.realization_targets;
    for selection in selections() {
        let subject = selection.subject.symbol;
        let provider = selection.provider.symbol;
        let consistent = if targets.is_empty() {
            selections()
                .filter(|row| row.subject.symbol == subject)
                .all(|row| row.provider.symbol == provider)
        } else {
            targets.iter().all(|target| {
                selections()
                    .find(|row| {
                        row.subject.symbol == subject
                            && row
                                .target
                                .is_none_or(|chosen| chosen.canonical_name() == *target)
                    })
                    .is_some_and(|row| row.provider.symbol == provider)
            })
        };
        let binding = typed_trees_to_prepared_typed_trees::ExplicitProviderBinding {
            requirement_symbol_id: subject.raw(),
            provider_symbol_id: provider.raw(),
            kind: prepared_source::side_table::ProviderBindingKind::BoundaryRequirement,
        };
        if consistent && !extent_providers.contains(&binding) {
            extent_providers.push(binding);
        }
    }
    let prepared_side_table =
        typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_options(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                specialization_requests: &request.specialization_requests,
                explicit_provider_bindings: &extent_providers,
            },
        );
    stats.record_prepared_side_table(&prepared_side_table);
    if !prepared_side_table.is_ok() {
        return Err(prepared_side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }

    if let Some(usage) = declaration_usage {
        usage.observe_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared_side_table,
            &source.parsed.files,
            crate::driver::declaration_usage::AdvisoryRoots::Product(entry_machine_name.as_deref()),
        );
    }

    let find_spec_by_machine_name = |name: &str| {
        prepared_side_table
            .specs
            .iter()
            .enumerate()
            .find_map(|(slot_index, spec)| {
                if spec.is_nested {
                    return None;
                }
                let handle = typed
                    .ast
                    .root_item_handles()
                    .iter()
                    .copied()
                    .find(|&handle| {
                        typed.dense_index.item_slot(handle) == Some(spec.declaration_index)
                    })?;
                let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
                    return None;
                };
                let span = machine.name.source_span();
                let is_user_product = source.parsed.files.get(span.source_id).is_some_and(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                });
                (is_user_product && machine.name.as_str(&typed.ast) == name)
                    .then(|| prepared_source::side_table::SpecId::from_zero_based(slot_index))
            })
    };
    let entry_specialization = entry_specialization.or_else(|| {
        if let Some(name) = explicit_entry_machine
            && let Some(spec) = find_spec_by_machine_name(name)
        {
            return Some(spec);
        }
        if let Some(entry_symbol) = prepared_product
            .root_bindings
            .first()
            .map(|binding| binding.implementation_symbol)
        {
            let entry_slot = typed
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|handle| {
                    if typed.resolved.item_symbol(&typed.dense_index, handle) == Some(entry_symbol)
                    {
                        typed.dense_index.item_slot(handle)
                    } else {
                        None
                    }
                })?;
            return prepared_side_table
                .specs
                .iter()
                .enumerate()
                .find(|(_, spec)| !spec.is_nested && spec.declaration_index == entry_slot)
                .map(|(slot_index, _)| {
                    prepared_source::side_table::SpecId::from_zero_based(slot_index)
                });
        }
        None
    });

    struct PreparedSideTableEntryContract<'a> {
        target_name: &'a str,
        boundary_schema: &'a str,
        physical_arrival_requirement: Option<String>,
        physical_parameters: Vec<String>,
        physical_result: Option<String>,
        physical_source_digest: [u8; 32],
        policy_symbol_id: Option<u32>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    }

    let type_ref_leaf_name = |type_ref: syntax_trees::types::TypeReferenceHandle| -> Option<&str> {
        match typed.ast.type_references.type_reference(type_ref) {
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                let raw = ident.as_str(&typed.ast);
                Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
            }
            syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                let raw = base_name.as_str(&typed.ast);
                Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
            }
            _ => None,
        }
    };

    let mut prepared_entry_contracts: Vec<PreparedSideTableEntryContract<'_>> = Vec::new();
    let mut extra_root_symbols: Vec<u32> = prepared_product
        .policy
        .native_export_machines
        .iter()
        .map(|export| export.symbol.raw())
        .collect();
    for binding in &prepared_product.root_bindings {
        let Some((target_name, _)) = binding.slot.split_once("::") else {
            continue;
        };
        if !source.product.calling_targets.is_empty()
            && !source.product.calling_targets.contains(&target_name)
        {
            continue;
        }
        let Some(profile) = source
            .product
            .targets
            .iter()
            .find(|profile| profile.name == target_name)
        else {
            continue;
        };
        let (Some(contract), Some(boundary_schema)) =
            (profile.entry_contract.as_ref(), profile.boundary_schema)
        else {
            continue;
        };
        if prepared_entry_contracts
            .iter()
            .any(|entry| entry.target_name == profile.name)
        {
            continue;
        }
        let custody = match contract.package_owner {
            Some(owner) => {
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(owner)
            }
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract,
        };
        let mut policy_symbol_id = None;
        let mut physical_arrival_requirement = None;
        let mut physical_parameters = Vec::new();
        let mut physical_result = None;

        if let Ok(selected_schema) = select_program_entry_contract_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &source.parsed.files,
            profile,
            Some(boundary_schema),
        ) && let syntax_trees::item::Item::Trait(boundary_trait) =
            typed.ast.root_item(selected_schema.schema_item)
        {
            let mut calling_policy_name: Option<String> = None;
            let mut physical_trait_names: Vec<String> = Vec::new();
            for &parent_ref in typed
                .ast
                .type_references
                .type_reference_handles(boundary_trait.parents)
            {
                match typed.ast.type_references.type_reference(parent_ref) {
                    syntax_trees::types::TypeReferenceNode::Generic {
                        base_name,
                        arguments,
                        ..
                    } => {
                        let raw = base_name.as_str(&typed.ast);
                        let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                        if leaf == "Calling"
                            && let Some(&arg_ref) = typed
                                .ast
                                .type_references
                                .type_reference_handles(*arguments)
                                .first()
                            && let Some(policy_name) = type_ref_leaf_name(arg_ref)
                        {
                            calling_policy_name = Some(policy_name.to_owned());
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        let raw = ident.as_str(&typed.ast);
                        let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                        if leaf != "ProgramStorageEntry" {
                            physical_trait_names.push(leaf.to_owned());
                        }
                    }
                    _ => {}
                }
            }

            for &handle in typed.ast.root_item_handles() {
                match typed.ast.root_item(handle) {
                    syntax_trees::item::Item::Conformance(conformance)
                        if policy_symbol_id.is_none() =>
                    {
                        let trait_raw = conformance.trait_name.as_str(&typed.ast);
                        let trait_leaf = trait_raw
                            .rsplit_once("::")
                            .map_or(trait_raw, |(_, tail)| tail);
                        let alias_matches = conformance
                            .alias
                            .as_ref()
                            .map(|alias| alias.as_str(&typed.ast))
                            .zip(calling_policy_name.as_deref())
                            .is_some_and(|(alias, expected)| alias == expected);
                        if trait_leaf == "CallingPolicy"
                            && alias_matches
                            && conformance.trait_name.source_span().source_id
                                == selected_schema.source_id
                            && let Some(sym) =
                                typed.resolved.item_symbol(&typed.dense_index, handle)
                        {
                            policy_symbol_id = Some(sym.raw());
                            if !extra_root_symbols.contains(&sym.raw()) {
                                extra_root_symbols.push(sym.raw());
                            }
                        }
                    }
                    syntax_trees::item::Item::Trait(phys_trait)
                        if physical_arrival_requirement.is_none()
                            && phys_trait.is_boundary
                            && phys_trait.name.source_span().source_id
                                == selected_schema.source_id
                            && physical_trait_names
                                .iter()
                                .any(|name| name == phys_trait.name.as_str(&typed.ast)) =>
                    {
                        let phys_trait_name = phys_trait.name.as_str(&typed.ast);
                        if let Some(&sig_handle) = typed
                            .ast
                            .items
                            .state_signatures(phys_trait.machines)
                            .first()
                        {
                            let sig = typed.ast.items.state_signature(sig_handle);
                            let method_name = sig.name.as_str(&typed.ast);
                            let qualified_phys_trait = match boundary_schema.rsplit_once("::") {
                                Some((prefix, _)) => format!("{prefix}::{phys_trait_name}"),
                                None => phys_trait_name.to_owned(),
                            };
                            physical_arrival_requirement =
                                Some(format!("{qualified_phys_trait}::{method_name}"));
                            for &param_handle in typed.ast.items.state_parameters(sig.parameters) {
                                let param = typed.ast.items.state_parameter(param_handle);
                                if let Some(ty_name) = type_ref_leaf_name(param.type_reference) {
                                    physical_parameters.push(ty_name.to_owned());
                                }
                            }
                            if let Some(ret_name) = type_ref_leaf_name(sig.return_type) {
                                physical_result = Some(ret_name.to_owned());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        prepared_entry_contracts.push(PreparedSideTableEntryContract {
            target_name: profile.name,
            boundary_schema,
            physical_arrival_requirement,
            physical_parameters,
            physical_result,
            physical_source_digest: contract.source_digest,
            policy_symbol_id,
            custody,
        });
    }

    let targets = judge_product_roster::lowering_targets(&source.product)?;
    let target = prepared_typed_trees_to_lowered_program::SideTableTarget {
        address_type: targets.address_model.map_or_else(
            semantic_vocabulary::IntegerType::supported_address_representation,
            |model| model.carrier.as_checking(),
        ),
        cpu_feature_policies: &targets.cpu_feature_policies,
    };
    let mut entry_specialization = entry_specialization;
    if review_declarations.is_some()
        || (entry_specialization.is_none()
            && prepared_product.policy.native_export_machines.is_empty())
    {
        let user_product_sources: Vec<source_text::SourceId> = source
            .parsed
            .files
            .files()
            .filter(|file| {
                file.origin == source_admission::SourceOrigin::User
                    && file.dependency_scope == source_provenance::DependencyScope::Product
            })
            .map(|file| file.source_id)
            .collect();
        if !user_product_sources.is_empty() {
            for &handle in typed.ast.root_item_handles() {
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && machine.type_parameters.is_empty()
                    && user_product_sources.contains(&machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && !extra_root_symbols.contains(&sym.raw())
                {
                    extra_root_symbols.push(sym.raw());
                    // With no authored entry, Stage 05 otherwise takes the
                    // primary file, which may be the already executed Build.
                    // Anchor its implicit root in the reviewed Product so
                    // boundary lookup uses the correct declaration scope.
                    if review_declarations.is_some()
                        && entry_specialization.is_none()
                        && prepared_product.policy.native_export_machines.is_empty()
                        && !machine.bodyless
                        && !machine.boundary
                        && source
                            .parsed
                            .files
                            .get(machine.name.source_span().source_id)
                            .is_some_and(|file| {
                                file.package_identity == source.product.subject
                                    && source.parsed.files.source_is_selected(file.source_id)
                            })
                    {
                        entry_specialization =
                            prepared_side_table.find_monomorphic_specialization(sym.raw());
                    }
                }
            }
        }
    }

    struct PreparedSideTableProviderMethod {
        method_name: String,
        requirement_name: String,
        parameter_types: Vec<String>,
        result_type: Option<String>,
    }
    struct PreparedSideTableProviderSelection {
        target_name: String,
        schema_name: String,
        trait_symbol_id: u32,
        provider_name: String,
        conformance_symbol_id: u32,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
        methods: Vec<PreparedSideTableProviderMethod>,
    }

    let mut fallback_targets: Vec<&str> = source
        .product
        .calling_targets
        .iter()
        .chain(source.product.realization_targets.iter())
        .copied()
        .collect();
    fallback_targets.sort_unstable();
    fallback_targets.dedup();

    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedSideTableProviderSelection> = Vec::new();
    for selection in prepared_product
        .providers
        .iter()
        .chain(prepared_product.default_providers.iter())
    {
        let Some(trait_def) = typed.ast.root_item_handles().iter().find_map(|&handle| {
            if typed.resolved.item_symbol(&typed.dense_index, handle)
                != Some(selection.subject.symbol)
            {
                return None;
            }
            match typed.ast.root_item(handle) {
                syntax_trees::item::Item::Trait(trait_def) if trait_def.is_boundary => {
                    Some(trait_def)
                }
                _ => None,
            }
        }) else {
            continue;
        };
        let Some(conformance) = typed.ast.root_item_handles().iter().find_map(|&handle| {
            if typed.resolved.item_symbol(&typed.dense_index, handle)
                != Some(selection.provider.symbol)
            {
                return None;
            }
            match typed.ast.root_item(handle) {
                syntax_trees::item::Item::Conformance(conformance) => Some(conformance),
                _ => None,
            }
        }) else {
            continue;
        };
        let conf_sym = selection.provider.symbol.raw();
        if !provider_conformance_symbols
            .iter()
            .any(|&(symbol, _)| symbol == conf_sym)
        {
            provider_conformance_symbols
                .push((conf_sym, prepared_product.providers.contains(selection)));
        }
        let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&typed.ast))
            .unwrap_or_else(|| {
                selection
                    .provider
                    .path
                    .rsplit("::")
                    .next()
                    .unwrap_or(&selection.provider.path)
            })
            .to_owned();
        let package = source
            .parsed
            .files
            .get(conformance.trait_name.source_span().source_id)
            .and_then(|file| file.package_identity)
            .or(source.product.subject);
        let custody = match package {
            Some(pkg) => semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg),
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        };
        let mut methods = Vec::new();
        for &sig_handle in typed.ast.items.state_signatures(trait_def.machines) {
            let sig = typed.ast.items.state_signature(sig_handle);
            let method_name = sig.name.as_str(&typed.ast).to_owned();
            let requirement_name = format!("{schema_name}::{method_name}");
            let mut parameter_types = Vec::new();
            for &param_handle in typed.ast.items.state_parameters(sig.parameters) {
                let param = typed.ast.items.state_parameter(param_handle);
                let ty_name = type_ref_leaf_name(param.type_reference)
                    .unwrap_or("value")
                    .to_owned();
                parameter_types.push(ty_name);
            }
            let result_type = sig.return_type.is_valid().then(|| {
                type_ref_leaf_name(sig.return_type)
                    .unwrap_or("value")
                    .to_owned()
            });
            methods.push(PreparedSideTableProviderMethod {
                method_name,
                requirement_name,
                parameter_types,
                result_type,
            });
        }
        if methods.is_empty() {
            continue;
        }
        let target_names: Vec<&str> = match selection.target {
            Some(target) => vec![target.canonical_name()],
            None => fallback_targets.clone(),
        };
        for target_name in target_names {
            if prepared_provider_selections
                .iter()
                .any(|row| row.target_name == target_name && row.schema_name == schema_name)
            {
                continue;
            }
            prepared_provider_selections.push(PreparedSideTableProviderSelection {
                target_name: target_name.to_owned(),
                schema_name: schema_name.clone(),
                trait_symbol_id: selection.subject.symbol.raw(),
                provider_name: provider_name.clone(),
                conformance_symbol_id: conf_sym,
                package,
                custody,
                methods: methods
                    .iter()
                    .map(|method| PreparedSideTableProviderMethod {
                        method_name: method.method_name.clone(),
                        requirement_name: method.requirement_name.clone(),
                        parameter_types: method.parameter_types.clone(),
                        result_type: method.result_type.clone(),
                    })
                    .collect(),
            });
        }
    }

    let mut native_services = Vec::new();
    if !prepared_product.native_supplies.is_empty() {
        use prepared_typed_trees_to_lowered_program::side_table_lowering::{
            NativeServiceInput, native_calling_policy, native_service_surface,
        };
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        for &handle in typed.ast.root_item_handles() {
            let syntax_trees::item::Item::Trait(definition) = typed.ast.root_item(handle) else {
                continue;
            };
            let Some(symbol) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
                continue;
            };
            let selected = prepared_product
                .native_supplies
                .iter()
                .filter(|supply| {
                    supply.selection.subject == symbol
                        && (fallback_targets.is_empty()
                            || fallback_targets.contains(&supply.selection.target.canonical_name()))
                })
                .map(|supply| supply.selection.requirement_name.as_str())
                .collect::<Vec<_>>();
            if selected.is_empty() {
                continue;
            }
            let span = definition.name.source_span();
            let refusal = |reason| vec![Diagnostic::error(reason).with_source_span(span)];
            let policy =
                native_calling_policy(&typed.ast, &typed.dense_index, &typed.resolved, definition)
                    .map_err(refusal)?;
            if let Some(plan) = policy
                && !extra_root_symbols.contains(&plan.raw())
            {
                extra_root_symbols.push(plan.raw());
            }
            let custody = source
                .parsed
                .files
                .get(span.source_id)
                .and_then(|file| file.package_identity)
                .or(source.product.subject)
                .map_or(DeclarationCustody::UnownedUser, DeclarationCustody::Package);
            native_services.push(NativeServiceInput {
                surface: native_service_surface(&typed.ast, definition).map_err(refusal)?,
                selected,
                policy,
                custody,
            });
        }
    }
    let (mut elaboration, extra_root_machines, conformance_members) =
        timings.record_result(stages::LOWER, || {
            prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_and_conformances(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared_side_table,
                    entry_specialization,
                },
                &extra_root_symbols,
                &provider_conformance_symbols,
                target,
            )
            .map_err(|refusal| {
                let diagnostic = Diagnostic::error(format!(
                    "side-table lowering refused ({:?} at {:?}: {})",
                    refusal.reason, refusal.site, refusal.detail
                ));
                vec![match refusal.source_span {
                    Some(span) => diagnostic.with_source_span(span),
                    None => diagnostic,
                }]
            })
        })?;
    stats.record_lowered_elaboration(&elaboration);

    let physical_param_slices: Vec<Vec<&str>> = prepared_entry_contracts
        .iter()
        .map(|entry| {
            entry
                .physical_parameters
                .iter()
                .map(String::as_str)
                .collect()
        })
        .collect();
    let entry_contract_inputs: Vec<_> = prepared_entry_contracts
        .iter()
        .zip(physical_param_slices.iter())
        .map(|(entry, params)| {
            let policy_machine = entry
                .policy_symbol_id
                .and_then(|symbol| extra_root_machines.machine_for_symbol(symbol));
            prepared_typed_trees_to_lowered_program::SideTableEntryContractInput {
                target_name: entry.target_name,
                boundary_schema: entry.boundary_schema,
                semantic_arrival_requirement: "ProgramStorageEntry::enter",
                physical_arrival_requirement: entry.physical_arrival_requirement.as_deref(),
                physical_parameters: params.as_slice(),
                physical_result: entry.physical_result.as_deref(),
                physical_source_digest: entry.physical_source_digest,
                policy_machine,
                custody: entry.custody,
            }
        })
        .collect();
    // Calling policies and native exports capture callable declarations in their proof scope.
    // Qualify the machines before taking that snapshot.
    crate::driver::side_table_pipeline::qualify_machine_identities_with_logical_paths(
        &mut elaboration,
        &typed.ast,
        &source.parsed.files,
    );
    prepared_typed_trees_to_lowered_program::side_table_lowering::attach_native_services(
        &mut elaboration,
        &native_services,
        &extra_root_machines,
        &source.parsed.files,
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;
    prepared_typed_trees_to_lowered_program::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &entry_contract_inputs,
        target.address_type,
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;
    if !prepared_product.policy.native_export_machines.is_empty() {
        prepared_typed_trees_to_lowered_program::side_table_lowering::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            None,
        );
    }
    if !prepared_provider_selections.is_empty() {
        let param_slices: Vec<Vec<Vec<&str>>> = prepared_provider_selections
            .iter()
            .map(|sel| {
                sel.methods
                    .iter()
                    .map(|method| method.parameter_types.iter().map(String::as_str).collect())
                    .collect()
            })
            .collect();
        let method_inputs: Vec<
            Vec<prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput<'_>>,
        > = prepared_provider_selections
            .iter()
            .zip(param_slices.iter())
            .map(|(sel, sel_params)| {
                sel.methods
                    .iter()
                    .zip(sel_params.iter())
                    .flat_map(|(method, params)| {
                        conformance_members
                            .iter()
                            .filter(move |member| {
                                member.conformance_symbol_id == sel.conformance_symbol_id
                                    && member.method_name == method.method_name
                            })
                            .map(move |member| {
                                prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput {
                                    method_name: method.method_name.as_str(),
                                    requirement_name: method.requirement_name.as_str(),
                                    candidate_machine: member.machine_id,
                                    boundary_id: member.boundary_id,
                                    parameter_types: params.as_slice(),
                                    result_type: method.result_type.as_deref(),
                                }
                            })
                    })
                    .collect()
            })
            .collect();
        let provider_inputs: Vec<
            prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput<'_>,
        > = prepared_provider_selections
            .iter()
            .zip(method_inputs.iter())
            .filter(|(_, methods)| !methods.is_empty())
            .map(|(sel, methods)| {
                prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput {
                    target_name: sel.target_name.as_str(),
                    schema_name: sel.schema_name.as_str(),
                    trait_symbol_id: sel.trait_symbol_id,
                    provider_name: sel.provider_name.as_str(),
                    conformance_symbol_id: sel.conformance_symbol_id,
                    package: sel.package,
                    custody: sel.custody,
                    methods: methods.as_slice(),
                }
            })
            .collect();
        prepared_typed_trees_to_lowered_program::attach_side_table_provider_selections(
            &mut elaboration,
            &provider_inputs,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    }
    let mut selection_declarations: Vec<
        semantic_vocabulary::source_selections::SelectionDeclaration,
    > = prepared_entry_contracts
        .iter()
        .map(
            |entry| semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: entry.boundary_schema.to_owned(),
                callable_identity: None,
                name: entry.boundary_schema.to_owned(),
                custody: entry.custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        )
        .collect();

    for service in native_services
        .iter()
        .filter(|service| service.policy.is_some())
    {
        let owner = service.surface.identity_text(service.surface.trait_name);
        selection_declarations.push(
            semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: owner.to_owned(),
                callable_identity: None,
                name: owner.to_owned(),
                custody: service.custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        );
    }
    let authored_grants: Vec<_> = prepared_product
        .policy
        .grants
        .iter()
        .map(|grant| authored_root_grant_from_side_table(grant, &source.parsed.files))
        .collect();
    let runtime_declarations = crate::RuntimePermissionDeclarations::from_side_tables(
        &typed.ast,
        &source.parsed.files,
        &authored_grants,
    );
    let behavior_exclusions: Vec<_> = prepared_product
        .policy
        .exclusions
        .iter()
        .map(publish_side_table_behavior_exclusion)
        .collect();
    let provider_work = settle_compiled_product_provider_work(&prepared_product, &source.product);

    let declaration_forms =
        prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
            prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared_side_table,
                entry_specialization,
            },
            target,
        )
        .map_err(|refusal| {
            vec![diagnostics::Diagnostic::error(format!(
                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                refusal.reason, refusal.site, refusal.detail
            ))]
        })?;
    // Ordinary compilation releases all frontend tables after lowering.
    drop(prepared_side_table);
    if let Some(declarations) = review_declarations {
        *declarations = Some(PackageDeclarations {
            syntax: typed,
            bodies: extra_root_machines.into_machines(),
        });
    } else {
        drop(typed);
    }

    let compilation =
        crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration_with_forms(
            elaboration,
            declaration_forms,
        );
    let (checked, accepted_advisories) = timings.record_scope(stages::JUDGE_SOURCE, |_| {
        lowered_program_to_checked_program::judge_publication(
            compilation,
            optimization,
            proof_policy,
        )
    })?;
    let advisories = accepted_advisories.get().to_vec();

    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        let mut prepared_pub =
            checked_program_to_psi::PreparedTerminalPublication::from_checked_program(
                checked.program(),
                terminal_codec::TerminalPublication::Portable,
            )?;
        if !selection_declarations.is_empty() {
            let mut questions =
                semantic_vocabulary::source_selections::SelectionQuestions::default();
            if let Ok(declarations) =
                arena::IdTable::from_rows(selection_declarations.into_iter().enumerate().map(
                    |(idx, decl)| {
                        (
                            semantic_vocabulary::SelectionDeclarationId::new((idx as u64) + 1)
                                .expect("nonzero selection declaration id"),
                            decl,
                        )
                    },
                ))
            {
                questions.declarations = declarations;
                prepared_pub = prepared_pub.with_selection_questions(questions);
            }
        }
        let produced = prepared_pub.publish(timings)?;
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "side-table portable publication seal failed: {error:?}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    let summary = checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
        Arc::clone(checked.program()),
        terminal_codec::TerminalPublication::Portable,
    )
    .with_source_map(Arc::clone(&source.parsed.files));

    let unsafe_services = admit_side_table_services(&summary, &source.product)?;
    stats.record_baseline(started.elapsed());
    let publication =
        judge_lowered_source::SourcePublication::from_side_table(accepted_advisories, stats);

    Ok(SideTableCompiledProduct {
        prepared: prepared_product,
        provider_work,
        runtime_declarations,
        behavior_exclusions,
        unsafe_services,
        summary,
        publication,
        psi,
        advisories,
        stats,
    })
}

pub(crate) struct CompletedProductSource {
    pub grants: Vec<symbols::root_grants::AuthoredRootGrant>,
    pub declarations: crate::compile_product::declarations::AdmittedProductDeclarations,
    #[cfg(test)]
    pub(crate) terminal_publication: Arc<judge_lowered_source::SourcePublication>,
    pub(crate) explicit_providers: Vec<provider_choice_inputs::ProviderSelection>,
    pub(crate) native_supplies: Vec<provider_choice_inputs::NativeBuildSupply>,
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
    pub(crate) exported_machine_symbols: Vec<symbol_resolved_trees::side_table::SymbolId>,
    pub(crate) summary: Option<Arc<checked_program_to_psi::AcceptedTerminalSummary>>,
}

fn native_supply_selection(
    selection: &SideTableNativeBindingSelection,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    schemas: &[terminal_psi::TerminalServiceSchema],
) -> Result<provider_choice_inputs::NativeBindingSelection, String> {
    use native_binding_declarations::NativeBindingOrigin;
    let supplier_package = selection
        .supplier_package
        .ok_or("native binding lost its supplying package")?;
    let (source, requirement_identity, service_declaration) = match &selection.origin {
        NativeBindingOrigin::Captured {
            source,
            requirement_identity,
            service_declaration,
        } => (
            source.clone(),
            requirement_identity.clone(),
            *service_declaration,
        ),
        NativeBindingOrigin::Local { request, author } => {
            let mut matching = formations
                .iter()
                .filter(|formation| formation.author == *author && formation.request == *request);
            let (Some(formation), None) = (matching.next(), matching.next()) else {
                return Err("native binding needs one exact Build formation".into());
            };
            let source = formation.seal(supplier_package)?;
            let mut declarations = schemas.iter().filter(|schema| {
                let surface = &schema.surface;
                surface.methods.iter().any(|method| {
                    surface.identities.text(method.requirement_identity) == source.requirement_path
                })
            });
            let (Some(schema), None) = (declarations.next(), declarations.next()) else {
                return Err("native binding needs one checked service declaration".into());
            };
            let identity = source.requirement_path.clone();
            (source, identity, schema.surface.declaration_commitment())
        }
    };
    if source.producer.package != supplier_package
        || source.source_occurrence_digest == [0; 32]
        || service_declaration == [0; 32]
        || requirement_identity.is_empty()
        || source.producer.callable_identity.is_empty()
        || source.producer.declaration_path.is_empty()
    {
        return Err(
            "native binding lost its checked declaration or Build source occurrence".into(),
        );
    }
    let subject = symbols::SymbolHandle::from_parts(selection.subject.raw(), 1);
    Ok(provider_choice_inputs::NativeBindingSelection {
        application: None,
        subject,
        requirement: subject,
        requirement_identity,
        service_declaration,
        target: selection.target,
        locator: selection.locator.clone(),
        producer: source.producer,
        source_occurrence_digest: source.source_occurrence_digest,
        supplier_package,
        source_span: selection.source_span,
    })
}

fn side_table_provider_to_selection(
    selection: &SideTableProviderSelection,
    activation: Option<&source_admission::RetainedDeclaration>,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Option<provider_choice_inputs::ProviderSelection> {
    let activation = activation?;
    let origin =
        source_declarations::declaration_selection::BuildSelectionOrigin::from_retained_parts(
            activation.clone(),
            activation.clone(),
            activation.span(),
            None,
        )
        .ok()?;
    Some(provider_choice_inputs::ProviderSelection {
        target: selection.target,
        subject: provider_choice_inputs::ProviderSelectionSubject::BoundaryTrait(
            provider_choice_inputs::ProviderSelectionIdentity {
                symbol: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
                application: provider_choice_inputs::ProviderApplicationId::default(),
                applied: false,
                application_identity: None,
                package,
                canonical_path: selection.subject.path.clone(),
                authored_path: selection.subject.path.clone(),
            },
        ),
        provider_type: provider_choice_inputs::ProviderSelectionIdentity {
            symbol: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            application: provider_choice_inputs::ProviderApplicationId::default(),
            applied: false,
            application_identity: None,
            package,
            canonical_path: selection.provider.path.clone(),
            authored_path: selection.provider.path.clone(),
        },
        record_constants: Vec::new(),
        composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
        origin,
    })
}

fn collect_supplied_provider_declarations(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
) -> Vec<(Option<String>, crate::SuppliedProviderDeclaration)> {
    let mut rows = Vec::with_capacity(explicit.len() + defaults.len());
    for selection in explicit.iter().chain(defaults.iter()) {
        let target = selection
            .target
            .map(|target| target.canonical_name().to_owned());
        let declaration = crate::SuppliedProviderDeclaration {
            slot: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
            slot_application: None,
            provider: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            provider_application: None,
        };
        if !rows.iter().any(|(existing_target, existing_decl)| {
            existing_target == &target && existing_decl == &declaration
        }) {
            rows.push((target, declaration));
        }
    }
    rows
}

fn boundary_matches_requirement_identity(label: &str, requirement_identity: &str) -> bool {
    if label == requirement_identity {
        return true;
    }
    if let Some((owner_path, method)) = requirement_identity.rsplit_once("::") {
        let owner = owner_path.rsplit("::").next().unwrap_or(owner_path);
        if !owner.is_empty() && !method.is_empty() {
            return label == format!("{owner}::{method}")
                || label.ends_with(&format!("::{owner}::{method}"));
        }
    }
    false
}

fn boundary_matches_provider_slot(label: &str, slot_path: &str) -> bool {
    let slot_leaf = slot_path.rsplit("::").next().unwrap_or(slot_path);
    label.starts_with(&format!("{slot_path}::"))
        || label.starts_with(&format!("{slot_leaf}::"))
        || label.contains(&format!("::{slot_leaf}::"))
        || label.contains(&format!("path\\({slot_leaf}::"))
        || label.contains(&format!("path\\\\({slot_leaf}::"))
}

impl CompletedProductSource {
    pub(crate) fn from_side_table(
        #[allow(unused_variables)]
        advisories: lowered_program_to_checked_program::AcceptedAdvisories,
        #[allow(unused_variables)] stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        Self {
            grants: Vec::new(),
            declarations:
                crate::compile_product::declarations::AdmittedProductDeclarations::default(),
            #[cfg(test)]
            terminal_publication: Arc::new(
                judge_lowered_source::SourcePublication::from_side_table(advisories, stats),
            ),
            explicit_providers: Vec::new(),
            native_supplies: Vec::new(),
            supplied_providers: Vec::new(),
            runtime_declarations: crate::RuntimePermissionDeclarations::from_parts(&[], Vec::new()),
            exclusions: Vec::new(),
            deployments: Vec::new(),
            numeric_supports: Vec::new(),
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            unsafe_services: Default::default(),
            review_package: false,
            requires_dependency_check: false,
            side_table_explicit_providers: Vec::new(),
            exported_machine_symbols: Vec::new(),
            summary: None,
        }
    }

    pub(crate) fn from_side_table_compiled(
        compiled: SideTableCompiledProduct,
        sources: &crate::source_inputs::SourceMap,
        inputs: &ProductSourceInputs<'_>,
        review_package: bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let grants: Vec<symbols::root_grants::AuthoredRootGrant> = compiled
            .prepared
            .policy
            .grants
            .iter()
            .map(|grant| authored_root_grant_from_side_table(grant, sources).0)
            .collect();
        let declarations = crate::compile_product::declarations::AdmittedProductDeclarations {
            service_audits: compiled
                .prepared
                .policy
                .declarations
                .service_audits
                .iter()
                .map(|symbol| symbols::SymbolHandle::from_parts(symbol.raw(), 1))
                .collect(),
        };
        let explicit_providers: Vec<provider_choice_inputs::ProviderSelection> = compiled
            .prepared
            .providers
            .iter()
            .filter_map(|selection| {
                side_table_provider_to_selection(
                    selection,
                    inputs.policy.activation,
                    inputs.subject,
                )
            })
            .collect();
        let native_supplies = compiled
            .prepared
            .native_supplies
            .iter()
            .map(|supply| {
                let selection = native_supply_selection(
                    &supply.selection,
                    inputs.native_bindings.formations,
                    &compiled.summary.module().interfaces.service_schemas,
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                            .with_source_span(supply.selection.source_span),
                    ]
                })?;
                Ok(provider_choice_inputs::NativeBuildSupply {
                    selection,
                    evaluation: Arc::clone(&supply.evaluation),
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let supplied_providers = collect_supplied_provider_declarations(
            &compiled.prepared.providers,
            &compiled.prepared.default_providers,
        );
        let deployments: Vec<String> = if !inputs.calling_targets.is_empty() {
            inputs
                .calling_targets
                .iter()
                .copied()
                .map(str::to_owned)
                .collect()
        } else {
            inputs
                .targets
                .iter()
                .map(|target| target.name.to_owned())
                .collect()
        };
        let numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities> =
            inputs
                .targets
                .iter()
                .map(|target| target.numeric_support.clone())
                .collect();
        let exported_machine_symbols: Vec<symbol_resolved_trees::side_table::SymbolId> = compiled
            .prepared
            .policy
            .native_export_machines
            .iter()
            .map(|export| export.symbol)
            .collect();
        let requires_dependency_check = !inputs.reach_policy.edges.is_empty();
        Ok(Self {
            grants,
            declarations,
            #[cfg(test)]
            terminal_publication: Arc::new(compiled.publication),
            explicit_providers,
            native_supplies,
            supplied_providers,
            runtime_declarations: compiled.runtime_declarations,
            exclusions: compiled.behavior_exclusions,
            deployments,
            numeric_supports,
            reach_policy: Arc::clone(&inputs.reach_policy),
            unsafe_services: compiled.unsafe_services,
            review_package,
            requires_dependency_check,
            side_table_explicit_providers: compiled.prepared.providers,
            exported_machine_symbols,
            summary: Some(Arc::new(compiled.summary)),
        })
    }

    #[cfg(test)]
    pub fn terminal_publication(&self) -> &Arc<judge_lowered_source::SourcePublication> {
        &self.terminal_publication
    }

    /// Keeps native supplies for `target` owned by `package` or matching a
    /// boundary requirement declared in this Product.
    pub(crate) fn retain_package_review_bindings(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        self.native_supplies
            .retain(|supply| supply.selection.target.canonical_name() == target);
        if self
            .native_supplies
            .iter()
            .all(|supply| supply.selection.supplier_package == package)
        {
            return Ok(());
        }
        let Some(summary) = self.summary.as_ref() else {
            self.native_supplies
                .retain(|supply| supply.selection.supplier_package == package);
            return Ok(());
        };
        let module = summary.module();
        let declared_labels: Vec<&str> = module
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|header| module.identities.text(header.identity))
            .collect();
        self.native_supplies.retain(|supply| {
            supply.selection.supplier_package == package
                || declared_labels.iter().any(|label| {
                    boundary_matches_requirement_identity(
                        label,
                        &supply.selection.requirement_identity,
                    )
                })
        });
        Ok(())
    }

    /// Validates dependency reach policies across every selected deployment.
    pub(crate) fn admit_dependency_uses(&self) -> Result<(), Vec<Diagnostic>> {
        if !self.requires_dependency_check {
            return Ok(());
        }
        let Some(summary) = self.summary.as_ref() else {
            return Ok(());
        };
        let module = summary.module();
        let identity = terminal_codec::terminal_psi_identity(module).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error:?}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        if self.deployments.is_empty() {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity(
                    module, identity,
                );
            let imported_calls = summary.dependency_calls();
            let source_reach = psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
                imported_calls: &imported_calls,
            };
            if let Some(entry) = summary.entry() {
                let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(entry),
                    &[],
                    None,
                    source_reach,
                    psi_provider_selections::dependency_reach::Findings::Admission,
                )?;
            }
            return Ok(());
        }
        for target in &self.deployments {
            let _ = self.prepare_provider_demand_for_module(module, identity, target)?;
        }
        Ok(())
    }

    /// Builds and seals deployment provider facts for `target` against this
    /// accepted side-table Product's published artifact.
    pub(crate) fn publish_target_providers(
        &self,
        artifact: &crate::PublishedPsi,
        target: &str,
    ) -> Result<checked_program_to_psi::PublishedTargetProviders, Vec<Diagnostic>> {
        let demand = self.prepare_provider_demand_for_module(
            artifact.semantic_module(),
            artifact.view().identity(),
            target,
        )?;
        let summary = self.summary.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]
        })?;
        summary.publish_target_providers(artifact, target, demand)
    }

    fn prepare_provider_demand_for_module(
        &self,
        module: &terminal_psi::TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        target: &str,
    ) -> Result<checked_program_to_psi::SourceProviderDemand, Vec<Diagnostic>> {
        if !self
            .deployments
            .iter()
            .any(|deployment| deployment == target)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let provider_reach =
            psi_provider_selections::logical_reach::ProviderReach::with_identity(module, identity);
        let entry = if !module.interfaces.program_entry_contracts.is_empty() {
            let contract = module.program_entry_contract(target).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
                ]
            })?;
            module.machine(contract.entry).ok_or_else(|| {
                vec![
                    Diagnostic::error("selected target entry has no exact executable machine")
                        .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
                ]
            })?;
            Some(contract.entry)
        } else {
            match module.entry {
                Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
                _ => None,
            }
        };
        let mut demand_roots: Vec<semantic_vocabulary::MachineId> = entry.into_iter().collect();
        if let Some(summary) = self.summary.as_ref() {
            for &symbol in &self.exported_machine_symbols {
                let handle = symbols::SymbolHandle::from_parts(symbol.raw(), 1);
                if let Some(machine) = summary.machine_of(handle)
                    && !demand_roots.contains(&machine)
                {
                    demand_roots.push(machine);
                }
            }
        }
        let mut labels: Vec<(semantic_vocabulary::BoundaryMachineId, String)> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|header| {
                let label = module
                    .identities
                    .text(header.identity)
                    .unwrap_or_default()
                    .to_owned();
                (header.id, label)
            })
            .collect();
        if labels.len() > 1 && !labels.is_sorted_by_key(|(boundary, _)| *boundary) {
            labels.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        let mut selected: Vec<semantic_vocabulary::BoundaryMachineId> = Vec::new();
        for selection in self.side_table_explicit_providers.iter().filter(|choice| {
            choice
                .target
                .is_none_or(|choice_target| choice_target.canonical_name() == target)
        }) {
            for (boundary_id, label) in &labels {
                if boundary_matches_provider_slot(label, &selection.subject.path) {
                    selected.push(*boundary_id);
                }
            }
        }
        selected.sort_unstable();
        selected.dedup();

        let numeric_support = self
            .numeric_supports
            .iter()
            .find(|support| support.target == target);
        let closed = provider_reach.close_roots_with_numeric_support(
            target,
            &demand_roots,
            &selected,
            numeric_support,
        )?;
        let mut roots = demand_roots;
        if !selected.is_empty() {
            roots.extend(
                closed
                    .bindings()
                    .iter()
                    .filter(|row| selected.binary_search(&row.boundary).is_ok())
                    .map(|row| row.machine),
            );
        }
        if roots.len() > 1 {
            if !roots.is_sorted() {
                roots.sort_unstable();
            }
            roots.dedup();
        }
        let imported_calls = if self.reach_policy.edges.is_empty() {
            Default::default()
        } else {
            self.summary
                .as_ref()
                .map(|summary| summary.dependency_calls())
                .unwrap_or_default()
        };
        let source_reach = psi_provider_selections::dependency_reach::SourceReach {
            policy: &self.reach_policy,
            unsafe_services: &self.unsafe_services,
            imported_calls: &imported_calls,
        };
        let audit = self.review_package
            && self
                .summary
                .as_ref()
                .is_none_or(|summary| !summary.is_invocation());
        let mut admitted_paths = Vec::new();
        for root in roots {
            admitted_paths.extend(
                psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(root),
                    closed.bindings(),
                    Some(target),
                    source_reach,
                    if audit {
                        psi_provider_selections::dependency_reach::Findings::PackageAudit
                    } else {
                        psi_provider_selections::dependency_reach::Findings::Admission
                    },
                )?,
            );
        }
        let mut bindings: Vec<checked_program_to_psi::SourceNativeBinding> = Vec::new();
        for supply in self
            .native_supplies
            .iter()
            .filter(|supply| supply.selection.target.canonical_name() == target)
        {
            let mut matched_count = 0usize;
            for &boundary in closed.requirements() {
                let Some(label) = module
                    .boundary_machine(boundary)
                    .and_then(|row| module.identities.text(row.identity))
                else {
                    continue;
                };
                if !boundary_matches_requirement_identity(
                    label,
                    &supply.selection.requirement_identity,
                ) {
                    continue;
                }
                matched_count += 1;
                if matched_count > 1 {
                    bindings.push(Err(
                        "Build native binding has competing exact boundary occurrences".into(),
                    ));
                    continue;
                }
                let mut materialization = supply.materialization();
                materialization.requirement_identity = label.to_owned();
                bindings.push(Ok(materialization));
            }
        }
        let review = audit.then(|| {
            let mut applications = Vec::new();
            let mut unused_generic_imports = Vec::new();
            for supply in self
                .native_supplies
                .iter()
                .filter(|supply| supply.selection.target.canonical_name() == target)
            {
                let mut matched = false;
                for (boundary_id, label) in &labels {
                    if boundary_matches_requirement_identity(
                        label,
                        &supply.selection.requirement_identity,
                    ) {
                        let mut materialization = supply.materialization();
                        materialization.requirement_identity = label.clone();
                        applications.push((*boundary_id, materialization));
                        matched = true;
                    }
                }
                if !matched {
                    unused_generic_imports.push(supply.materialization());
                }
            }
            checked_program_to_psi::SourcePackageReviewRequirements {
                admitted_paths,
                numeric: Ok(Vec::new()),
                bindings: Ok(checked_program_to_psi::SourceNativeBindingInventory {
                    applications,
                    unused_generic_imports,
                }),
            }
        });
        Ok(checked_program_to_psi::SourceProviderDemand::Target {
            closed,
            labels,
            bindings,
            review,
        })
    }
}

/// Selects the entry point for checking a Product.
#[derive(Clone, Copy)]
pub(crate) enum ProductEntry<'a> {
    BuildBindings,
    PackageReview,
    Inspection(&'a str),
}

/// Replace deferred dependency-service references on the root's edges with the
/// identities resolved by the Product, and refuse any non-root edge whose
/// requester handoff left a deferred service unresolved.
#[cfg(test)]
fn resolve_deferred_services(
    mut policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    resolved: &[(String, Vec<String>)],
) -> Result<Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>, Vec<Diagnostic>> {
    let Some(first_edge) = policy
        .edges
        .iter()
        .position(|edge| edge.max_reach.deferred_service_paths().next().is_some())
    else {
        return Ok(policy);
    };

    // Keep an owned policy in its original allocation and leave a shared
    // policy untouched when no edge needs a replacement.
    let root = policy.root;
    for edge in &mut Arc::make_mut(&mut policy).edges[first_edge..] {
        let Some(first_path) = edge.max_reach.deferred_service_paths().next() else {
            continue;
        };
        let unresolved = |path: &str| {
            format!(
                "dependency `{}` ceiling names Build service `{path}`, which the Product did not resolve",
                edge.alias
            )
        };
        if edge.requester != root {
            return Err(vec![
                Diagnostic::error(unresolved(first_path))
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
            ]);
        }
        edge.max_reach = edge
            .max_reach
            .resolve_deferred(|path| {
                resolved
                    .iter()
                    .find(|(authored, _)| authored == path)
                    .map(|(_, identities)| identities.clone())
                    .ok_or_else(|| unresolved(path))
            })
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
                ]
            })?;
    }
    Ok(policy)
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

fn validate_side_table_declaration_scope(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    declaration_scope: Option<&declaration_scope::ProductDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    use syntax_trees::types::TypeReferenceNode;

    let mut declarations: Vec<(u32, source_text::SourceId, bool, &str)> = Vec::new();
    for &handle in resolved.ast.root_item_handles() {
        let Some(symbol) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        else {
            continue;
        };
        let (decl_source, is_public, name) = match resolved.ast.root_item(handle) {
            Item::Machine(machine) => (
                machine.name.source_span().source_id,
                machine.is_public,
                machine.name.as_str(&resolved.ast),
            ),
            Item::Trait(trait_def) => (
                trait_def.name.source_span().source_id,
                trait_def.is_public,
                trait_def.name.as_str(&resolved.ast),
            ),
            Item::Data(data_def) => (
                data_def.name.source_span().source_id,
                data_def.is_public,
                data_def.name.as_str(&resolved.ast),
            ),
            Item::Const(const_def) => (
                const_def.name.source_span().source_id,
                const_def.is_public,
                const_def.name.as_str(&resolved.ast),
            ),
            Item::Domain(domain_def) => (
                domain_def.name.source_span().source_id,
                domain_def.is_public,
                domain_def.name.as_str(&resolved.ast),
            ),
            Item::Conformance(conformance) => (
                conformance.trait_name.source_span().source_id,
                conformance.is_public,
                conformance.trait_name.as_str(&resolved.ast),
            ),
            _ => continue,
        };
        declarations.push((symbol.raw(), decl_source, is_public, name));
    }
    declarations.sort_unstable_by_key(|entry| entry.0);

    let check_reference = |requester_source: source_text::SourceId,
                           target_raw: u32,
                           span: source_text::SourceSpan|
     -> Result<(), Vec<Diagnostic>> {
        let Ok(index) = declarations.binary_search_by_key(&target_raw, |entry| entry.0) else {
            return Ok(());
        };
        let (_, owner_source, is_public, name) = declarations[index];
        if requester_source == owner_source {
            return Ok(());
        }
        let requester_pkg = files
            .get(requester_source)
            .and_then(|file| file.package_identity);
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            return Ok(());
        };
        if requester_pkg == owner_pkg {
            return Ok(());
        }
        if let Some(scope) = declaration_scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "selecting `{name}` from another package requires a direct dependency"
                ))
                .with_source_span(span),
            ]);
        }
        if !is_public {
            return Err(vec![
                Diagnostic::error(format!("`{name}` is private to another package"))
                    .with_source_span(span),
            ]);
        }
        Ok(())
    };

    for (slot, handle) in resolved.dense_index.expressions.handles() {
        let Some(target_raw) = resolved.side_table.expr_syms.get_raw_slot(slot) else {
            continue;
        };
        let span = resolved.ast.expressions.source_span(handle);
        check_reference(span.source_id, target_raw, span)?;
    }

    for (slot, handle) in resolved.dense_index.type_references.handles() {
        let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) else {
            continue;
        };
        let span = match resolved.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => ident.source_span(),
            TypeReferenceNode::Generic { base_name, .. } => base_name.source_span(),
            _ => continue,
        };
        check_reference(span.source_id, target_raw, span)?;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::PackageKeyIdentity;
    use semantic_vocabulary::dependency_reach::{
        DependencyReach, DependencyServiceEdge, ExecutionReachPolicy,
    };

    #[test]
    fn native_supply_requires_exact_formation_and_service_commitments() {
        use crate::declaration_selection::{
            BuildOperation, NativeBindingFormation, ProductDeclarationOperand,
            ProductDeclarationRequest,
        };
        use native_binding_declarations::NativeBindingOrigin;
        use semantic_vocabulary::source_selections::ProductTarget;

        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let request = Arc::new(ProductDeclarationRequest {
            source_span: Default::default(),
            operation: BuildOperation::NativeBinding,
            operands: vec![ProductDeclarationOperand {
                application: None,
                path: "Clock::now".into(),
                source_span: Default::default(),
            }]
            .into_boxed_slice(),
        });
        let mut formation = NativeBindingFormation {
            request: request.clone(),
            author: Default::default(),
            author_package: Some(package),
            root_scope: true,
            declaration_path: "build".into(),
            callable_identity: "build(@mutable Build)".into(),
            source_occurrence_digest: [9; 32],
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
        };
        let mut selection = SideTableNativeBindingSelection {
            supplier_package: Some(package),
            target: ProductTarget::LinuxX86_64,
            subject: symbol_resolved_trees::side_table::SymbolId::new(1).unwrap(),
            requirement_name: "now".into(),
            locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
            source_span: Default::default(),
            origin: NativeBindingOrigin::Local {
                request,
                author: formation.author,
            },
        };
        let mut schema = terminal_psi::TerminalServiceSchema {
            declaration: terminal_psi::TerminalIdentityIndex(1),
            application: terminal_psi::TerminalIdentityIndex(1),
            surface: Default::default(),
        };
        let surface = Arc::make_mut(&mut schema.surface);
        surface.trait_name = surface.identities.intern("Clock");
        surface.methods.push(Default::default());
        surface.methods[0].name = "now".into();
        surface.methods[0].requirement_identity = surface.identities.intern("Clock::now");
        let commitment = surface.declaration_commitment();
        let schemas = std::slice::from_ref(&schema);
        let forms = std::slice::from_ref(&formation);
        let local = native_supply_selection(&selection, forms, schemas).unwrap();
        assert_eq!(local.service_declaration, commitment);
        assert_eq!(
            local.source_occurrence_digest,
            formation.source_occurrence_digest
        );
        assert_eq!(
            local.producer.callable_identity,
            formation.callable_identity
        );
        assert_eq!(local.requirement_identity, "Clock::now");
        assert!(native_supply_selection(&selection, &[], schemas).is_err());
        assert!(native_supply_selection(&selection, forms, &[]).is_err());
        assert!(
            native_supply_selection(&selection, &[formation.clone(), formation.clone()], schemas)
                .is_err()
        );
        assert!(
            native_supply_selection(&selection, forms, &[schema.clone(), schema.clone()]).is_err()
        );
        formation.source_occurrence_digest = [0; 32];
        assert!(native_supply_selection(&selection, &[formation.clone()], schemas).is_err());
        formation.source_occurrence_digest = [12; 32];
        selection.origin = NativeBindingOrigin::Captured {
            source: formation.seal(package).unwrap(),
            requirement_identity: "Clock::now".into(),
            service_declaration: commitment,
        };
        let captured = native_supply_selection(&selection, &[], &[]).unwrap();
        assert_eq!(captured.service_declaration, commitment);
        assert_eq!(captured.source_occurrence_digest, [12; 32]);
        if let NativeBindingOrigin::Captured {
            service_declaration,
            ..
        } = &mut selection.origin
        {
            *service_declaration = [0; 32];
        }
        assert!(native_supply_selection(&selection, &[], &[]).is_err());
    }

    #[test]
    fn resolve_deferred_services_fast_paths_resolves_root_and_refuses_unresolved() {
        let root_key = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let child_key = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();

        let unchanged_policy = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(root_key),
                package: child_key,
                alias: "child".to_owned(),
                max_reach: DependencyReach::from_checked_services(["svc::clock".to_owned()]),
            }],
            ..Default::default()
        });
        let unchanged = resolve_deferred_services(Arc::clone(&unchanged_policy), &[])
            .expect("policy without deferred services should succeed");
        assert!(Arc::ptr_eq(&unchanged_policy, &unchanged));

        let root_deferred = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(root_key),
                package: child_key,
                alias: "child".to_owned(),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            }],
            ..Default::default()
        });
        let resolved = resolve_deferred_services(
            Arc::clone(&root_deferred),
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        )
        .expect("root deferred service should resolve");
        assert!(resolved.edges[0].max_reach.admits("app::log"));
        assert!(
            resolved.edges[0]
                .max_reach
                .deferred_service_paths()
                .next()
                .is_none()
        );

        let missing_err = resolve_deferred_services(root_deferred, &[])
            .expect_err("missing root deferred service must fail");
        assert_eq!(
            missing_err[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
        );

        let non_root_deferred = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(child_key),
                package: child_key,
                alias: "nested".to_owned(),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            }],
            ..Default::default()
        });
        let non_root_err = resolve_deferred_services(
            non_root_deferred,
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        )
        .expect_err("non-root unresolved deferred service must fail");
        assert_eq!(
            non_root_err[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
        );
    }

    #[test]
    fn deferred_services_keep_each_edges_normalized_ceiling_past_sixteen_edges() {
        let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let mut edges = (0..17)
            .map(|index| DependencyServiceEdge {
                requester: None,
                package: child,
                alias: format!("child{index}"),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            })
            .collect::<Vec<_>>();
        edges[16].max_reach = DependencyReach::from_checked_services([
            "app::clock".to_owned(),
            DependencyReach::deferred_service("dep::Log"),
            DependencyReach::deferred_service("dep::Read"),
        ]);
        let policy = Arc::new(ExecutionReachPolicy {
            edges,
            ..Default::default()
        });
        let services = [
            (
                "dep::Read".to_owned(),
                vec!["app::io".to_owned(), "app::read".to_owned()],
            ),
            (
                "dep::Log".to_owned(),
                vec!["app::io".to_owned(), "app::log".to_owned()],
            ),
        ];
        let missing = resolve_deferred_services(Arc::clone(&policy), &services[1..])
            .expect_err("a missing service on the last edge must refuse the whole policy");
        assert!(missing[0].message.contains("child16"));
        assert!(missing[0].message.contains("dep::Read"));
        assert_eq!(
            policy.edges[0].max_reach.deferred_service_paths().next(),
            Some("dep::Log")
        );

        let allocation = Arc::as_ptr(&policy);
        let resolved = resolve_deferred_services(policy, &services).unwrap();
        assert_eq!(Arc::as_ptr(&resolved), allocation);
        for edge in &resolved.edges[..16] {
            assert!(edge.max_reach.services().eq(["app::io", "app::log"]));
        }
        assert!(resolved.edges[16].max_reach.services().eq([
            "app::clock",
            "app::io",
            "app::log",
            "app::read"
        ]));
    }

    #[test]
    fn prepare_product_from_side_tables_runs_end_to_end_without_typed_trees() {
        use super::{
            ProductPolicyInputs, ProductSourceInputs, SideTableProviderWork,
            prepare_product_from_side_tables, settle_provider_work_from_side_tables,
        };
        use crate::compile_product::entries::source_targets::SourceTarget;
        use crate::declaration_selection::{
            BuildOperation, ExecutedProductSelection, ProductDeclarationOperand,
            ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
        };
        use semantic_vocabulary::source_selections::ProductTarget;
        use semantic_vocabulary::{ProgramEntrySchema, ProgramEntrySourceContract};
        use std::path::PathBuf;
        use std::sync::Arc;
        use symbol_resolved_trees::side_table::SymbolId;

        let build_source = "machine build() { }\n";
        let core_source =
            "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\n";
        let product_source = "\
public boundary trait Logger {
    machine log() reaches none;
}
data StdLogger { level: u32; }
machine main() { }
";
        let mut build_sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let mut build_file = build_sources
            .add_with_metadata(
                PathBuf::from("build.omg"),
                build_source.to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        build_file.dependency_scope = source_provenance::DependencyScope::Build;
        let build_source_id = build_file.source_id;

        let mut sources = crate::source_inputs::SourceMap::from_files(vec![build_file]);
        let core_source_id = sources
            .add_with_metadata(
                PathBuf::from("core/entry.omg"),
                core_source.to_owned(),
                PathBuf::from("core"),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        let product_source_id = sources
            .add_with_metadata(
                PathBuf::from("src/main.omg"),
                product_source.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for (source_id, text) in [
            (build_source_id, build_source),
            (core_source_id, core_source),
            (product_source_id, product_source),
        ] {
            let lexed =
                source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex product source");
            source_parser::parse_with_origin(
                &mut syntax,
                source_id,
                Arc::from(text),
                Some(true),
                &lexed,
            )
            .expect("parse product source");
        }
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let build_span =
            source_text::SourceSpan::new(build_source_id, source_text::Span::new(8, 13));
        let provider_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(0, 5),
            ),
            operation: BuildOperation::ProviderSelection,
            operands: vec![
                ProductDeclarationOperand {
                    path: "Logger".to_owned(),
                    source_span: build_span,
                    application: None,
                },
                ProductDeclarationOperand {
                    path: "StdLogger".to_owned(),
                    source_span: build_span,
                    application: None,
                },
            ]
            .into_boxed_slice(),
        });
        let declared = vec![Arc::clone(&provider_req)];
        let executed = vec![ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: Some(ProductTarget::LinuxX86_64),
            request: provider_req,
            selecting_machine: Some(build_span),
            composition: None,
        }];
        let targets = vec![SourceTarget {
            name: "linux_x86_64",
            entry: ProgramEntrySourceContract {
                owner: "linux_x86_64",
                slot_name: "ProgramEntry",
                schema: ProgramEntrySchema::HostedApplication,
                semantic_arrival_requirement: "core::ProgramEntry::run",
                visible_parameters: &[],
            },
            boundary_schema: None,
            alternate_entries: Vec::new(),
            entry_contract: None,
            layout: None,
            address_model: None,
            cpu_feature_policies: None,
            numeric_support: language_core::float_operations::NumericTargetCapabilities {
                target: "linux_x86_64",
                operations: Vec::new(),
            },
        }];
        let root_binding_requests = vec![ProductEntryBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: RootBindingSelection::AuthoredPath("main".to_owned()),
            source_span: build_span,
        }];
        let inputs = ProductSourceInputs {
            reach_policy: Arc::new(ExecutionReachPolicy::default()),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &targets,
            realization_targets: &["linux_x86_64"],
            calling_targets: &["linux_x86_64"],
            subject: None,
            root_binding_requests: &root_binding_requests,
            policy: ProductPolicyInputs {
                declared: &declared,
                executed: &executed,
                ..ProductPolicyInputs::default()
            },
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 0,
            automatic_discharge: crate::AutomaticDischargeMode::Default,
        };

        let activation = SymbolId::new(1).expect("non-zero symbol id");
        let prepared = prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            Some(activation),
            &inputs,
        )
        .expect("end-to-end side-table product preparation should succeed");

        assert_eq!(prepared.providers.len(), 1);
        assert_eq!(prepared.root_bindings.len(), 1);
        assert_eq!(prepared.roster.external_roots.len(), 1);
        assert_eq!(prepared.roster.entry_shapes.len(), 1);
        assert_eq!(prepared.roster.entry_shapes[0].requirement_name, "run");
        assert_eq!(prepared.roster.layout_scopes.len(), 1);
        assert_eq!(prepared.roster.provider_choices.selections.len(), 1);

        let slot_sym = prepared.providers[0].subject.symbol;
        let provider_sym = prepared.providers[0].provider.symbol;
        let work = settle_provider_work_from_side_tables(
            &[slot_sym],
            &[],
            &prepared.providers,
            &[],
            &[],
            "linux_x86_64",
        );
        assert!(matches!(work, SideTableProviderWork::JudgeProviders(ref s) if s.len() == 1));
        let settled = settle_provider_work_from_side_tables(
            &[slot_sym],
            &[provider_sym],
            &prepared.providers,
            &[],
            &[],
            "linux_x86_64",
        );
        assert_eq!(settled, SideTableProviderWork::Complete);
    }
}
