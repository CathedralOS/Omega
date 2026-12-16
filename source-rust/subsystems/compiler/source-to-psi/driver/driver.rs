//! Run one requested source compilation through target-neutral stages 00–07.

/*
Mechanism (Notes Last Updated: 2026-12-11)

We drive the target-neutral `source-to-psi` pipeline from settled source inputs
through checked Psi publication:
  - 00–01 (`parse_source_batch`): lex and parse source batches.
  - 02–03 (`resolve_and_type`): resolve symbols and type-check declarations;
    Build callers can pause at a `SourceTypingCheckpoint` to query declarations
    or extend the package scope, then resume via `publish_stage_with_typing`.
  - 04–06 (`prepare_typed_source`, `judge_lowered_source`): prepare typed source,
    run checked compile-time invocations (returning their values to preparation),
    lower to Terminal Psi, and obtain the sole checker verdict in stage 06.
  - 07 (`ProductSourceInputs::publish`): seal and publish `PublishedPsi`, then
    project target-specific provider demand via `published_target`.

Product builds and Build scripts both travel through this same 05–06 judgment
before publication so there is no second checker path.
*/

/*
Scope Boundary

This module owns target-neutral source compilation only. It does not select
native providers, allocate registers, emit object files, or execute Build scripts
(see `psi-to-code/driver/driver.rs` and `build/project_build.rs`).
*/

/*
Why advisories are collected after `publish` rather than during stage 06:

The lowered-form checker computes optional advisories lazily when read. Pulling
`checked.terminal_publication.advisories()` only when the caller passed
`Some(advisories)` avoids paying advisory scan cost on quiet builds and keeps
stage-06 timing measurements isolated to proof/semantic judgment.
*/

/*
Lifecycle (one deployment vs. shared multi-target judgment):

  // 1. Call `publish_stage(source, entry, advisories, decl_usage, accounting, timings)`
  //    (or `publish_stage_with_typing` when resuming from a retained `SourceTypingCheckpoint`).
  // 2. For each deployment target sharing that checked judgment, call
  //    `published_target(psi.clone(), &checked, target_name, subject)` so deployments
  //    reuse the same `PublishedPsi` artifact and differ only in provider demand.
*/

mod advisories;
#[path = "compile_build/compile_build.rs"]
pub(crate) mod compile_build;
#[path = "compile_product/compile_product.rs"]
pub mod compile_product;
#[path = "../compile_time_invocations/compile_time_invocations.rs"]
pub mod compile_time_invocations;
pub mod core_store;
pub(crate) mod declaration_usage;
pub mod frontend_stats;
pub(crate) mod judge_lowered_source;
pub(crate) mod package_handoff;
#[path = "parse_source_batch/parse_source_batch.rs"]
pub(crate) mod parse_source_batch;
pub(crate) mod prepare_typed_source;
#[cfg(feature = "publication-profile")]
mod profile;
pub mod registered_tests;
#[path = "resolve_and_type/resolve_and_type.rs"]
pub(crate) mod resolve_and_type;
pub(crate) mod rewrite_analysis;
pub mod side_table_core_store;
pub mod side_table_pipeline;
pub(crate) mod stage_sources;
pub mod streaming_pipeline;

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
    publish_stage_with_typing_and_stats(
        source,
        retained,
        entry,
        advisories,
        declaration_usage,
        accounting,
        timings,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn publish_stage_with_typing_and_stats(
    source: StageSource<'_>,
    retained: Option<SourceTypingCheckpoint>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
    mut stats: Option<&mut frontend_stats::FrontendStageStats>,
) -> Result<(PublishedPsi, CompletedProductSource), Vec<Diagnostic>> {
    let started_at = stats.as_ref().map(|_| std::time::Instant::now());
    if retained.is_none()
        && side_table_pipeline::is_standalone_side_table_eligible(&source.product)
        && let Some(entry_name) = match entry {
            ProductEntry::BuildBindings => Some(None),
            ProductEntry::Inspection(machine) => Some(Some(machine)),
            _ => None,
        }
    {
        let mut observed_usage = declaration_usage
            .as_ref()
            .map(|_| crate::DeclarationUsageAdvisories::default());
        if let Ok((psi, checked_side_table)) =
            side_table_pipeline::publish_standalone_stage_via_side_tables(
                &source.parsed,
                &source.product,
                entry_name,
                observed_usage.as_mut(),
                timings,
            )
        {
            if let Some(stats) = stats {
                *stats = checked_side_table.stats;
                if let Some(started) = started_at {
                    stats.record_baseline(started.elapsed());
                }
            }
            if let (Some(target_usage), Some(observed)) = (declaration_usage, observed_usage) {
                target_usage.extend(&observed);
            }
            if let Some(advisories) = advisories {
                let found = timings
                    .record_result(artifacts::compile_timings::source::ADVISORIES, || {
                        Ok::<_, Vec<Diagnostic>>(checked_side_table.advisories.get())
                    })?;
                advisories.extend_from_slice(found);
            }
            let completed = CompletedProductSource::from_side_table(
                checked_side_table.advisories,
                checked_side_table.stats,
            );
            return Ok((psi, completed));
        }
    }
    if let Some(stats) = stats.as_deref_mut() {
        stats.record_syntax(&source.parsed.syntax.trees);
    }
    let (product, continuation) = match retained {
        Some(checkpoint) => (source.product, checkpoint),
        None => timings.record_scope(stages::RESOLVE_SOURCE, |timings| {
            #[cfg(feature = "publication-profile")]
            let _window = profile::start(timings.is_enabled(), "resolve");
            source.resolve(timings)
        })?,
    };
    let checked = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
        #[cfg(feature = "publication-profile")]
        let _window = profile::start(timings.is_enabled(), "judge");
        product.judge(continuation, entry, accounting, timings)
    })?;
    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        #[cfg(feature = "publication-profile")]
        let _window = profile::start(timings.is_enabled(), "publish");
        // A root application is reviewed as an executable even when the
        // package manager requested the judgment. Only entryless package
        // inventories can carry pending native registrations.
        if matches!(entry, ProductEntry::PackageReview)
            && checked.terminal_publication.accepted()?.entry().is_none()
        {
            checked.terminal_publication.review_package(
                &product.optimizations,
                product.declaration_scope.as_deref().map(|scope| scope as _),
                timings,
            )
        } else {
            product.publish(&checked, timings)
        }
    })?;
    if let Some(stats) = stats {
        stats.record_completed_product(&checked, started_at.map(|instant| instant.elapsed()));
    }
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
        .for_published_target(checked.terminal_publication().as_legacy()?, target)?;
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
