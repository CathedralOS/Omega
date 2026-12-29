// Public facade for checking and publishing Omega source as portable Terminal Psi
// (`PublishedPsi`) or target-bound programs (`PublishedTargetProgram`). Each entry point
// (`check`, `compile`, `publish_product_source`, `compile_for_target`,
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
    BuildEntry, BuildSourceCheck, BuildStageSource, PendingBuildImport, ProductDeclarationFrontier,
    ProductDeclarationSource, ResolvedBuildProviderBacking, SideTableBuildInterval,
    SideTableBuildInvocation, SideTableBuildJudgment, stdlib_build,
};
pub use driver::declaration_usage::DeclarationUsageAdvisories;
pub use driver::frontend_stats::{
    FrontendStageStats, LoweredPsiStageCounts, PreparedStageCounts, ResolvedStageCounts,
    StageBaselineSnapshot, SyntaxStageCounts, TypedStageCounts,
};
pub use driver::package_handoff::{InterpretedProviderSelections, PackageHandoffDeclarations};
pub use driver::parse_source_batch::{
    CompilationSources, DeclarationHeader, DeclarationKind, FileImportAdvisories,
    ParsedSourceBatch, ParsedSourceSummary, RetainedSourceParse, ScannedUseImport, SourceImport,
    SourceImportTarget, SourceInput, SourceItems, SourceSyntax, scan_use_imports,
};
pub use driver::side_table_pipeline::{
    DEFAULT_BUNDLED_CORE_FILES, SideTableCheckedProgram, SideTableLoweredCompilation,
    SideTablePipelineRequest, append_bundled_core_files, check_syntax_via_side_tables,
    publish_syntax_via_side_tables,
};
pub use driver::stage_sources::ParsedStageSources;
pub use driver::{compile_product, compile_time_invocations, registered_tests};
pub use inspection::{InspectionLocation, SourceInspection, inspect_with_origins};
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
pub use lowered_program_to_checked_program::{
    AutomaticDischargeMode, ProofSession, warm_integer_proof_prefix,
};
pub use source_declarations::source_selections::RootBinding;
pub use source_declarations::source_selections::WireCompatibilityDemand;

use representations::{declaration_selection, source_inputs, source_symbols};

use compile_product::{ProductEntry, ProductSourceInputs};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

pub type PublishedPsi = Arc<terminal_codec::CanonicalTerminalArtifact>;

/// Captured files include generated source from earlier stages.
/// Bindings belong to this compilation's selected packages and source identities.
pub struct StageSource<'a> {
    /// Source requests share the parser tables via `Arc`, keeping saved Psi requests small and clones cheap.
    pub parsed: Arc<ParsedStageSources>,
    pub product: ProductSourceInputs<'a>,
}

/// Release process-local retained parse and core-typing caches once frontend
/// resolution has completed and Stage 06 checking is about to run.
pub fn release_in_process_frontend_caches() {
    driver::parse_source_batch::clear_in_process_parses();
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
    let compiled =
        compile_product::compile_product_via_side_tables(&source, declaration_usage, timings)?;
    Ok(compiled.advisories)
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
    compile_with_proof_session(source, None, advisories, declaration_usage, timings)
}

pub fn compile_with_proof_session(
    source: StageSource<'_>,
    session: Option<&ProofSession>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedPsi, Vec<Diagnostic>> {
    let publication = publish_source(source, session, advisories, declaration_usage, timings)?;
    admit_portable(&publication.checked, publication.unavailable)?;
    Ok(publication.artifact)
}

#[inline]
fn admit_portable(
    checked: &compile_product::CompletedProductSource,
    unavailable: Vec<(Box<str>, Vec<Diagnostic>)>,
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

pub fn compile_for_target_with_proof_session(
    source: StageSource<'_>,
    target: &str,
    session: Option<&ProofSession>,
    advisories: Option<&mut Vec<Diagnostic>>,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    verify_deployment(&source, target)?;
    publish_source(
        source,
        session,
        advisories,
        None,
        &mut CompileTimings::default(),
    )?
    .for_target(target)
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
    unavailable: Vec<(Box<str>, Vec<Diagnostic>)>, // Calling targets whose deployment entry failed; deferred to `for_target` / `admit_portable`.
    artifact: PublishedPsi,
    checked: compile_product::CompletedProductSource,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl PublishedProductSource {
    pub fn artifact(&self) -> &PublishedPsi {
        &self.artifact
    }

    pub fn for_target(&self, target: &str) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
        if let Some((_, errors)) = self
            .unavailable
            .iter()
            .find(|(name, _)| name.as_ref() == target)
        {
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

/// The full binding roster is checked together. Only available deployments
/// contribute physical calling contracts to the shared product.
struct DeploymentTargets<'a> {
    pub calling: Vec<&'a str>,
    pub realization: Vec<&'a str>,
    pub unavailable: Vec<(Box<str>, Vec<Diagnostic>)>,
}

impl<'a> ProductSourceInputs<'a> {
    fn deployment_targets(&self) -> DeploymentTargets<'a> {
        let mut calling = Vec::new();
        let mut unavailable = Vec::new();
        for &name in self.calling_targets {
            match self.deployment_entry(name) {
                Ok(()) => calling.push(name),
                Err(errors) => unavailable.push((Box::from(name), errors)),
            }
        }
        let realization = self
            .realization_targets
            .iter()
            .copied()
            .filter(|target| calling.contains(target))
            .collect();
        DeploymentTargets {
            calling,
            realization,
            unavailable,
        }
    }
}

/// One checked product and the package whose permissions govern its deployments.
#[derive(Clone)]
pub struct CheckedDeployment {
    pub compiled: Arc<compile_product::SideTableCompiledProduct>,
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
}

/// A single source judgment can serve several targets. Entry and dependency
/// refusals belong to their target even when a sibling can be prepared.
pub struct CheckedDeployments {
    source: CheckedDeployment,
    admissions: Arc<[(Box<str>, Result<(), Vec<Diagnostic>>)]>,
}

impl CheckedDeployments {
    pub fn compiled(&self) -> &compile_product::SideTableCompiledProduct {
        &self.source.compiled
    }

    pub fn contains(&self, target: &str) -> bool {
        self.admissions
            .iter()
            .any(|(name, _)| name.as_ref() == target)
    }

    pub fn for_target(&self, target: &str) -> Result<CheckedDeployment, Vec<Diagnostic>> {
        self.admissions
            .iter()
            .find(|(name, _)| name.as_ref() == target)
            .map(|(_, result)| result)
            .ok_or_else(|| unselected_deployment(target))?
            .as_ref()
            .map_err(Clone::clone)?;
        Ok(self.source.clone())
    }
}

impl StageSource<'_> {
    pub fn compile_deployments(
        self,
        usage: Option<&mut DeclarationUsageAdvisories>,
        timings: &mut CompileTimings,
    ) -> Result<CheckedDeployments, Vec<Diagnostic>> {
        self.compile_deployments_with_proof_session(None, usage, timings)
    }

    pub fn compile_deployments_with_proof_session(
        self,
        proof_session: Option<&ProofSession>,
        usage: Option<&mut DeclarationUsageAdvisories>,
        timings: &mut CompileTimings,
    ) -> Result<CheckedDeployments, Vec<Diagnostic>> {
        let targets = self.product.deployment_targets();
        let mut source = StageSource {
            parsed: self.parsed,
            product: ProductSourceInputs {
                calling_targets: &targets.calling,
                realization_targets: &targets.realization,
                ..self.product
            },
        };
        let mut compiled = compile_product::compile_product_via_side_tables_with_proof_session_mut(
            &mut source,
            proof_session,
            usage,
            timings,
        )?;
        // Compilation settles demanded layouts in each target scope. A default
        // on another row need not participate in this row's constant evaluation.
        let admissions = targets
            .unavailable
            .into_iter()
            .map(|(name, errors)| (name, Err(errors)))
            .chain(targets.calling.iter().map(|&name| {
                (
                    Box::from(name),
                    compiled.admit_and_settle_dependency_uses(&source, name),
                )
            }))
            .collect();
        Ok(CheckedDeployments {
            source: CheckedDeployment {
                compiled: Arc::new(compiled),
                subject: source.product.subject,
            },
            admissions,
        })
    }
}

pub fn publish_product_source(
    source: StageSource<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    publish_source(source, None, advisories, declaration_usage, timings)
}

pub(crate) fn publish_product_source_with_origins(
    source: StageSource<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    publish_source_with_entry(
        source,
        ProductEntry::BuildBindingsWithOrigins,
        advisories,
        declaration_usage,
        timings,
    )
}

fn publish_source(
    source: StageSource<'_>,
    session: Option<&ProofSession>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    publish_source_with_entry(
        source,
        session.map_or(ProductEntry::BuildBindings, ProductEntry::EmitPsi),
        advisories,
        declaration_usage,
        timings,
    )
}

fn publish_source_with_entry(
    source: StageSource<'_>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<PublishedProductSource, Vec<Diagnostic>> {
    let targets = source.product.deployment_targets();
    let subject = source.product.subject;
    let (artifact, checked) = driver::publish_stage(
        StageSource {
            parsed: source.parsed,
            product: ProductSourceInputs {
                realization_targets: &targets.realization,
                calling_targets: &targets.calling,
                ..source.product
            },
        },
        entry,
        advisories,
        declaration_usage,
        timings,
        None,
    )?;
    Ok(PublishedProductSource {
        unavailable: targets.unavailable,
        artifact,
        checked,
        subject,
    })
}

pub fn verify_deployment(source: &StageSource<'_>, target: &str) -> Result<(), Vec<Diagnostic>> {
    if source.product.calling_targets.contains(&target) {
        Ok(())
    } else {
        Err(unselected_deployment(target))
    }
}

fn unselected_deployment(target: &str) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "source program did not select deployment target `{target}`"
        ))
        .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
    ]
}

pub fn inspect(source: StageSource<'_>, machine: &str) -> Result<PublishedPsi, Vec<Diagnostic>> {
    driver::publish_stage(
        source,
        ProductEntry::Inspection(machine),
        None,
        None,
        &mut CompileTimings::default(),
        None,
    )
    .and_then(|(artifact, checked)| {
        checked.admit_dependency_uses()?;
        Ok(artifact)
    })
}

pub use driver::compile_product::policy::declaration_lookup::opaque_representations::OpaqueRepresentationCopyDisposition;

pub use driver::stage_sources::{SourceFrontends, SourcePreparation};

/// Release thread-local frontend, proof, semantic, and wire scratch retained on this thread.
pub fn purge_thread_local_scratch() {
    driver::parse_source_batch::purge_thread_local_scratch();
    source_lexer::purge_thread_local_scratch();
    source_parser::purge_thread_local_scratch();
    terminal_semantics::purge_thread_local_scratch();
    terminal_codec::purge_thread_local_scratch();
    terminal_psi::purge_thread_local_scratch();
    semantic_vocabulary::purge_thread_local_scratch();
}
