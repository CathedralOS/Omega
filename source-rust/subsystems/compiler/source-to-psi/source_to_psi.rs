// Public facade for checking and publishing Omega source as portable Terminal Psi
// (`PublishedPsi`) or target-bound programs (`PublishedTargetProgram`). Each entry point
// (`check`, `compile`, `publish_product_source`, `compile_for_target`, `review_package`,
// `inspect`) names its stopping point and delegates numbered stage transformations to
// `driver/` while enforcing deployment-target selection, retained-declaration continuity,
// and portable dependency admission.

// Scope boundary: this crate root owns the public request surface and admission gates
// only; numbered frontend stages live in `driver/` and target code generation lives in
// `psi-to-code`.

// Provenance: public-boundary integration tests live in `tests/stage_source.rs` and
// `tests/saved_sync_coverage.rs`.

#![forbid(unsafe_code)]

#[path = "driver/driver.rs"]
mod driver;
mod inspection;

pub use checked_program_to_psi::Section6InterfaceBundle;
pub use driver::compile_build::{
    BuildSourceCheck, BuildStageSource, PendingBuildImport, ProductDeclarationFrontier,
    ProductDeclarationSource, ResolvedBuildProviderBacking, SideTableBuildInterval,
    SideTableBuildInvocation, SideTableBuildJudgment,
};
pub use driver::core_store::{
    CoreArtifactBackend, backend as core_artifact_backend, register_core_artifact_backend,
};
pub use driver::declaration_usage::DeclarationUsageAdvisories;
pub use driver::frontend_stats::{
    FrontendStageStats, LoweredPsiStageCounts, PreparedStageCounts, ResolvedStageCounts,
    StageBaselineSnapshot, SyntaxStageCounts, TypedStageCounts,
};
pub use driver::interface_summary_store::{
    InterfaceStoreMissReason, RetainedUpstreamInterface, SECTION6_STORE_SUBLANE,
    UpstreamInterfaceLoadOutcome, UpstreamSourceUnit, admit_section6_interface_bytes,
    clear_in_process_interface_summaries, decode_and_verify_store_envelope, encode_store_envelope,
    load_or_compile_upstream_interface, load_retained_upstream_interface,
    package_interface_source_key, store_retained_upstream_interface,
};
pub use driver::package_handoff::{InterpretedProviderSelections, PackageHandoffDeclarations};
pub use driver::parse_source_batch::{
    CompilationSources, FileImportAdvisories, ParsedSourceBatch, ParsedSourceSummary,
    RetainedSourceParse, SourceImport, SourceImportTarget, SourceInput, SourceItems, SourceSyntax,
};
pub use driver::side_table_core_store::{
    SideTableCoreSnapshot, build_bundled_core_snapshot, bundled_core_snapshot,
    clear_custom_side_table_core_snapshots, default_bundled_core_snapshot,
};
pub use driver::side_table_pipeline::{
    DEFAULT_BUNDLED_CORE_FILES, SideTableCheckedProgram, SideTableLoweredCompilation,
    SideTableModularPsiPublication, SideTablePipelineRequest, append_bundled_core_files,
    check_syntax_via_side_tables, lower_syntax_to_psi_via_side_tables,
    publish_modular_psi_via_side_tables, publish_syntax_via_side_tables,
    publish_syntax_via_side_tables_with_timings,
};
pub use driver::stage_sources::ParsedStageSources;
pub use driver::streaming_pipeline::{
    BodyRetentionReason, ProgramArena, RetainedMachineBody, ScratchArena, StreamedMachineIndex,
    StreamedMachineResult, StreamingLoweredCompilation, StreamingPipelineOutput,
    StreamingPipelineRequest, StreamingPipelineStats, stream_program_via_side_tables,
};
pub use driver::{compile_product, compile_time_invocations, registered_tests};
pub use inspection::{
    InspectionLocation, SourceInspection, inspect_with_origins, inspect_with_origins_and_timings,
};
pub use representations::{PublishedTargetProgram, RuntimePermissionDeclarations, publication};

pub mod representations;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;

pub use artifacts::compile_timings::CompileTimings;
pub use driver::prepare_typed_source::SourcePreparationFailure;
pub use driver::rewrite_analysis::{
    RewriteSourceId, RewriteSpan, SourceRewriteAnalysis, SourceRewriteFinding,
    SourceRewriteFindingKind, SourceRewriteQuery, SourceRewriteSnapshot, StagedSourceOverride,
    analyze_source_rewrites, recheck_staged_source_rewrites,
};
pub use lowered_program_to_checked_program::{AutomaticDischargeMode, warm_integer_proof_prefix};
pub use source_declarations::source_selections::RootBinding;
pub use source_declarations::source_selections::WireCompatibilityDemand;

use representations::{declaration_selection, source_inputs, source_state, source_symbols};

use compile_product::{ProductEntry, ProductSourceInputs};
use diagnostics::{Diagnostic, DriverRefusalKind};
// @Temporary: empty placeholder retained while callers still thread `RetainedProductTyping`.
#[derive(Clone, Default)]
pub(crate) struct SourceTypingCheckpoint;
use std::sync::Arc;

pub type PublishedPsi = Arc<terminal_codec::CanonicalTerminalArtifact>;

/// Opaque resolved/typed Product checkpoint (`02..03`) retained for reuse across
/// registered tests and Product checking or publication on the same `ProductStage`.
#[derive(Clone)]
pub struct RetainedProductTyping(pub(crate) SourceTypingCheckpoint);

/// Captured files include generated source from earlier stages.
/// Bindings belong to this compilation's selected packages and source identities.
pub struct StageSource<'a> {
    /// Source requests own the parser tables. Boxing them keeps saved Psi requests small.
    pub parsed: Box<ParsedStageSources>,
    pub product: ProductSourceInputs<'a>,
}

/// Release process-local retained parse and core-typing caches once frontend
/// resolution has completed and Stage 06 checking is about to run.
pub fn release_in_process_frontend_caches() {
    driver::parse_source_batch::clear_in_process_parses();
}

/// Share the portable route between direct source requests and the compiler facade.
/// Keep observations private until provider and dependency admission succeeds.
fn try_portable_product(
    source: &StageSource<'_>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Option<compile_product::SideTableCompiledProduct> {
    if !SideTablePipelineRequest::is_product_stage_source_eligible(source) {
        return None;
    }
    // Stage timings and usage advisories into local accumulators so a declined portable
    // attempt leaves caller-visible metrics and advisories untouched.
    let mut observed = declaration_usage
        .as_ref()
        .map(|_| DeclarationUsageAdvisories::default());
    let mut attempt = if timings.is_enabled() {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    };
    let compiled = SideTablePipelineRequest::compile_stage_product(
        source,
        None,
        observed.as_mut(),
        &mut attempt,
    )
    .ok()?;
    if !compiled.ready_for_portable_source(source) {
        return None;
    }
    timings.extend(&attempt);
    if let (Some(usage), Some(observed)) = (declaration_usage, observed) {
        usage.extend(&observed);
    }
    Some(compiled)
}

/// Return the source judgment's advisories as soon as the Product is checked.
pub fn check(
    source: StageSource<'_>,
    timings: &mut CompileTimings,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    check_with_declaration_usage(source, None, timings)
}

pub fn check_with_declaration_usage(
    source: StageSource<'_>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    check_with_retained_typing_and_declaration_usage(source, None, declaration_usage, timings)
}

pub fn check_with_retained_typing_and_declaration_usage(
    source: StageSource<'_>,
    retained: Option<RetainedProductTyping>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    let mut declaration_usage = declaration_usage;
    if retained.is_none()
        && let Some(compiled) =
            try_portable_product(&source, declaration_usage.as_deref_mut(), timings)
    {
        return Ok(compiled.advisories);
    }
    {
        let _ = retained;
        let compiled = SideTablePipelineRequest::compile_stage_product(
            &source,
            None,
            declaration_usage,
            timings,
        )?;
        Ok(compiled.advisories)
    }
}

pub fn compile(
    source: StageSource<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
) -> Result<PublishedPsi, Vec<Diagnostic>> {
    compile_with_timings(source, advisories, None, &mut CompileTimings::default())
}

pub fn compile_with_timings(
    source: StageSource<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedPsi, Vec<Diagnostic>> {
    if let Some(activation) = source.product.policy.activation {
        let expected = activation.source();
        let rejoined = source.parsed.files.files().any(|file| {
            (file.continues_capture_of(expected)
                && file.package_identity == expected.package_identity)
                || (source.product.subject.is_none()
                    && file.origin == source_admission::SourceOrigin::User
                    && (file.continues_capture_of(expected) || expected.continues_capture_of(file)))
                || (file.package_identity == source.product.subject
                    && file.continues_capture_of(expected))
        });
        if !rejoined {
            return Err(vec![Diagnostic::error(
                "retained declaration is absent or changed in the admitted source context",
            )]);
        }
    }
    let mut declaration_usage = declaration_usage;
    if let Some(compiled) = try_portable_product(&source, declaration_usage.as_deref_mut(), timings)
    {
        if let Some(advisories) = advisories {
            advisories.extend(compiled.advisories);
        }
        return Ok(compiled.psi);
    }
    let publication = publish_product_source(source, advisories, declaration_usage, timings)?;
    admit_portable(&publication.checked, publication.unavailable)?;
    Ok(publication.artifact)
}

#[inline]
fn admit_portable(
    checked: &compile_product::CompletedProductSource,
    unavailable: Vec<(String, Vec<Diagnostic>)>,
) -> Result<(), Vec<Diagnostic>> {
    if !unavailable.is_empty() {
        return Err(unavailable
            .into_iter()
            .flat_map(|(_, errors)| errors)
            .collect());
    }
    checked.admit_dependency_uses()
}

pub fn compile_for_target(
    source: StageSource<'_>,
    target: &str,
    advisories: Option<&mut Vec<Diagnostic>>,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    compile_for_target_with_advisories(
        source,
        target,
        advisories,
        None,
        &mut CompileTimings::default(),
    )
}

pub fn compile_for_target_with_advisories(
    source: StageSource<'_>,
    target: &str,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    verify_deployment(&source, target)?;
    publish_product_source(source, advisories, declaration_usage, timings)?.for_target(target)
}

/// One source judgment and its portable artifact. Each deployment settles its own
/// provider demand against this judgment and retains its own target inputs.
pub struct PublishedProductSource {
    unavailable: Vec<(String, Vec<Diagnostic>)>, // Calling targets whose deployment entry failed; deferred to `for_target` / `admit_portable`.
    artifact: PublishedPsi,
    checked: compile_product::CompletedProductSource,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl PublishedProductSource {
    pub fn artifact(&self) -> &PublishedPsi {
        &self.artifact
    }

    pub fn for_target(&self, target: &str) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
        if let Some((_, errors)) = self.unavailable.iter().find(|(name, _)| name == target) {
            return Err(errors.clone());
        }
        driver::published_target(
            Arc::clone(&self.artifact),
            &self.checked,
            target,
            self.subject,
        )
    }
}

pub fn publish_product_source(
    source: StageSource<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    publish_product_source_with_retained_typing(
        source,
        None,
        advisories,
        declaration_usage,
        timings,
    )
}

pub fn publish_product_source_with_retained_typing(
    source: StageSource<'_>,
    retained: Option<RetainedProductTyping>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    let mut calling_targets = Vec::new();
    let mut unavailable = Vec::new();
    for &name in source.product.calling_targets {
        match source.product.deployment_entry(name) {
            Ok(()) => calling_targets.push(name),
            Err(errors) => unavailable.push((name.to_owned(), errors)),
        }
    }
    // The full binding roster still undergoes source checking. Only an available
    // deployment can contribute its physical calling contract to the shared Psi.
    let realization_targets: Vec<_> = source
        .product
        .realization_targets
        .iter()
        .copied()
        .filter(|target| calling_targets.contains(target))
        .collect();
    let mut publication = publish_product_with_typing(
        StageSource {
            parsed: source.parsed,
            product: ProductSourceInputs {
                realization_targets: &realization_targets,
                calling_targets: &calling_targets,
                ..source.product
            },
        },
        retained,
        ProductEntry::BuildBindings,
        advisories,
        declaration_usage,
        &mut Default::default(),
        timings,
    )?;
    publication.unavailable = unavailable;
    Ok(publication)
}

pub fn review_package(
    source: StageSource<'_>,
    target: &str,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
) -> Result<(CheckedPackageDeclarations, PublishedTargetProgram), Vec<Diagnostic>> {
    let package = source.product.subject.ok_or_else(|| {
        vec![
            Diagnostic::error("package review requires a named source subject")
                .with_refusal_kind(DriverRefusalKind::MissingNamedPackage),
        ]
    })?;
    verify_deployment(&source, target)?;
    let PublishedProductSource {
        artifact,
        mut checked,
        subject,
        ..
    } = publish_product(
        source,
        ProductEntry::PackageReview,
        None,
        None,
        accounting,
        &mut CompileTimings::default(),
    )?;
    checked.retain_package_review_bindings(package, target)?;
    let declarations = CheckedPackageDeclarations {
        published_program: artifact.view().identity(),
        explicit_providers: checked.explicit_providers.clone(),
        native_supplies: checked
            .native_supplies
            .iter()
            .map(|row| row.supply.clone())
            .collect(),
        service_audits: std::mem::take(&mut checked.declarations.service_audits),
        root_grants: checked.grants.clone(),
        supplied_providers: checked.supplied_providers.clone(),
    };
    let target = driver::published_target(artifact, &checked, target, subject)?;
    Ok((declarations, target))
}

fn verify_deployment(source: &StageSource<'_>, target: &str) -> Result<(), Vec<Diagnostic>> {
    if source.product.calling_targets.contains(&target) {
        Ok(())
    } else {
        Err(vec![
            Diagnostic::error(format!(
                "source program did not select deployment target `{target}`"
            ))
            .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
        ])
    }
}

fn publish_product(
    source: StageSource<'_>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    publish_product_with_typing(
        source,
        None,
        entry,
        advisories,
        declaration_usage,
        accounting,
        timings,
    )
}

fn publish_product_with_typing(
    source: StageSource<'_>,
    retained: Option<RetainedProductTyping>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    let subject = source.product.subject;
    let (artifact, checked) = driver::publish_stage_with_typing(
        source,
        retained.map(|typing| typing.0),
        entry,
        advisories,
        declaration_usage,
        accounting,
        timings,
    )?;
    Ok(PublishedProductSource {
        unavailable: Vec::new(),
        artifact,
        checked,
        subject,
    })
}

/// A complete source judgment and its deployment share one frozen owner.
pub struct CheckedPackageDeclarations {
    published_program: terminal_psi::TerminalPsiIdentity,
    explicit_providers: Vec<compile_product::provider_declarations::ProviderSelection>,
    native_supplies: Vec<provider_choice_inputs::NativeBuildSupply>,
    service_audits: Vec<symbols::SymbolHandle>,
    root_grants: Vec<symbols::root_grants::AuthoredRootGrant>,
    supplied_providers: Vec<(Option<String>, SuppliedProviderDeclaration)>,
}

impl CheckedPackageDeclarations {
    pub fn published_program(&self) -> terminal_psi::TerminalPsiIdentity {
        self.published_program
    }
    pub fn explicit_providers(
        &self,
    ) -> &[compile_product::provider_declarations::ProviderSelection] {
        &self.explicit_providers
    }
    pub fn native_supplies(&self) -> &[provider_choice_inputs::NativeBuildSupply] {
        &self.native_supplies
    }
    pub fn service_audits(&self) -> &[symbols::SymbolHandle] {
        &self.service_audits
    }
    pub fn root_grants(&self) -> &[symbols::root_grants::AuthoredRootGrant] {
        &self.root_grants
    }
}

/// A checked provider supply from the accepted roster, preserving exact static
/// applications for both explicit Build selections and dependency defaults.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuppliedProviderDeclaration {
    pub slot: symbols::SymbolHandle,
    pub slot_application: Option<String>,
    pub provider: symbols::SymbolHandle,
    pub provider_application: Option<String>,
}

impl CheckedPackageDeclarations {
    pub fn supplied_declarations(
        &self,
        target: &str,
    ) -> Result<Vec<SuppliedProviderDeclaration>, Vec<Diagnostic>> {
        let mut declarations = Vec::new();
        for (entry_target, declaration) in &self.supplied_providers {
            if entry_target
                .as_deref()
                .is_none_or(|selected| selected == target)
                && !declarations.contains(declaration)
            {
                declarations.push(declaration.clone());
            }
        }
        Ok(declarations)
    }
}

pub fn inspect(source: StageSource<'_>, machine: &str) -> Result<PublishedPsi, Vec<Diagnostic>> {
    driver::publish_stage(
        source,
        ProductEntry::Inspection(machine),
        None,
        None,
        &mut Default::default(),
        &mut CompileTimings::default(),
    )
    .and_then(|(artifact, checked)| {
        checked.admit_dependency_uses()?;
        Ok(artifact)
    })
}

// @Note: no-op hook retained for CLI callers after core-store writes became synchronous.
pub fn flush_pending_core_store_writes() {}

pub use driver::compile_product::policy::declaration_lookup::opaque_representations::OpaqueRepresentationCopyDisposition;

pub use driver::stage_sources::{SourceFrontends, SourcePreparation};
