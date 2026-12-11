//! Run one requested source compilation. Parse batches stream through 00–01.
//! Build can pause the 02–03 resolver and typer to query declarations or extend
//! the package scope. Product and Build both prepare typed source and use the
//! same 05–06 judgment before publishing through 07.
//! Compile-time calls run checked invocations and return their values to preparation.

#[path = "compile_build/compile_build.rs"]
pub(crate) mod compile_build;
#[path = "compile_product/compile_product.rs"]
pub mod compile_product;
#[path = "../compile_time_invocations/compile_time_invocations.rs"]
pub mod compile_time_invocations;
pub mod core_store;
pub(crate) mod declaration_usage;
pub(crate) mod judge_lowered_source;
pub(crate) mod package_handoff;
#[path = "parse_source_batch/parse_source_batch.rs"]
pub(crate) mod parse_source_batch;
pub(crate) mod prepare_typed_source;
pub mod registered_tests;
#[path = "resolve_and_type/resolve_and_type.rs"]
pub(crate) mod resolve_and_type;
pub(crate) mod rewrite_analysis;
pub(crate) mod stage_sources;

use crate::{
    CompileTimings, PublishedPsi, PublishedTargetProgram, RuntimePermissionDeclarations,
    SourceTypingCheckpoint, StageSource,
};
use artifacts::compile_timings::source as stages;
use compile_product::{
    CompletedProductSource, ProductEntry, ProductSourceInputs, admit_test_discovery,
    prepare_lower_and_check,
};
use diagnostics::Diagnostic;

pub(crate) fn publish_stage(
    source: StageSource<'_>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
) -> Result<(PublishedPsi, CompletedProductSource), Vec<Diagnostic>> {
    publish_stage_with_typing(
        source,
        None,
        entry,
        advisories,
        declaration_usage,
        accounting,
        timings,
    )
}

pub(crate) fn publish_stage_with_typing(
    source: StageSource<'_>,
    retained: Option<SourceTypingCheckpoint>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
) -> Result<(PublishedPsi, CompletedProductSource), Vec<Diagnostic>> {
    let (product, continuation) = match retained {
        Some(checkpoint) => (source.product, checkpoint),
        None => timings.record_scope(stages::RESOLVE_SOURCE, |timings| source.resolve(timings))?,
    };
    let checked = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
        product.judge(continuation, entry, accounting, timings)
    })?;
    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        product.publish(&checked, timings)
    })?;
    if let Some(declaration_usage) = declaration_usage {
        declaration_usage.extend(&checked.declaration_usage);
    }
    if let Some(advisories) = advisories {
        // The checker searches for its advisories only when they are read,
        // so their cost is recorded here rather than in Psi 06.
        let found = timings
            .record_result(artifacts::compile_timings::source::ADVISORIES, || {
                Ok::<_, Vec<Diagnostic>>(checked.terminal_publication.advisories())
            })?;
        advisories.extend_from_slice(found);
    }
    Ok((psi, checked))
}

impl ProductSourceInputs<'_> {
    pub(crate) fn admit_tests(
        &self,
        continuation: SourceTypingCheckpoint,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            typed_trees::TypedTrees,
            Vec<source_declarations::source_selections::TestGroupRegistration>,
        ),
        Vec<Diagnostic>,
    > {
        admit_test_discovery(continuation, self.clone(), timings)
    }

    pub(crate) fn judge(
        &self,
        continuation: SourceTypingCheckpoint,
        entry: ProductEntry<'_>,
        accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
        timings: &mut CompileTimings,
    ) -> Result<CompletedProductSource, Vec<Diagnostic>> {
        prepare_lower_and_check(continuation, self.clone(), entry, accounting, timings)
    }

    pub(crate) fn publish(
        &self,
        checked: &CompletedProductSource,
        timings: &mut CompileTimings,
    ) -> Result<PublishedPsi, Vec<Diagnostic>> {
        checked.terminal_publication.publish(
            &self.optimizations,
            self.declaration_scope.as_deref().map(|scope| scope as _),
            timings,
        )
    }
}

/// One deployment of a checked source judgment. Several deployments of the
/// same judgment share its artifact and differ only in their provider supply.
pub(crate) fn published_target(
    artifact: PublishedPsi,
    checked: &compile_product::CompletedProductSource,
    target: &str,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    let providers = checked
        .prepare_provider_demand(target)?
        .for_published_target(checked.terminal_publication(), target)?;
    Ok(PublishedTargetProgram {
        subject,
        artifact,
        providers,
        exclusions: checked.exclusions.iter().map(Into::into).collect(),
        runtime_declarations: RuntimePermissionDeclarations::from_checked(
            &checked.program,
            &checked.grants,
        ),
    })
}
