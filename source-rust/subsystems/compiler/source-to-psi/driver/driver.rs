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
use compile_product::{CompletedProductSource, ProductEntry, ProductSourceInputs};
#[cfg(feature = "legacy-typed-trees")]
use compile_product::{admit_test_discovery, prepare_lower_and_check};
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
    #[cfg(not(feature = "legacy-typed-trees"))]
    {
        let _ = (retained, accounting);
        let entry_name = match entry {
            ProductEntry::BuildBindings => None,
            ProductEntry::Inspection(machine) => Some(machine),
            _ => {
                return Err(vec![Diagnostic::error(
                    "source-free side-table publication does not support legacy ProductEntry fallback",
                )]);
            }
        };
        let mut observed_usage = declaration_usage
            .as_ref()
            .map(|_| crate::DeclarationUsageAdvisories::default());
        let (psi, checked_side_table) =
            side_table_pipeline::publish_standalone_stage_via_side_tables(
                &source.parsed,
                &source.product,
                entry_name,
                observed_usage.as_mut(),
                timings,
            )?;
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
    #[cfg(feature = "legacy-typed-trees")]
    {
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
}

impl ProductSourceInputs<'_> {
    #[cfg(feature = "legacy-typed-trees")]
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

    /// Discovers concrete zero-parameter top-level test machines for `source`
    /// directly via Stages `02 -> 04` additive side-tables (zero `TypedTrees`).
    #[allow(dead_code)]
    pub(crate) fn admit_tests_via_side_tables(
        source: &StageSource<'_>,
        name_prefix: Option<&str>,
        timings: &mut CompileTimings,
    ) -> Result<Vec<registered_tests::SideTableDiscoveredTest>, Vec<Diagnostic>> {
        registered_tests::discover_stage_tests_via_side_tables(source, name_prefix, timings)
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn judge(
        &self,
        continuation: SourceTypingCheckpoint,
        entry: ProductEntry<'_>,
        accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
        timings: &mut CompileTimings,
    ) -> Result<CompletedProductSource, Vec<Diagnostic>> {
        prepare_lower_and_check(continuation, self.clone(), entry, accounting, timings)
    }

    #[cfg(feature = "legacy-typed-trees")]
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
#[cfg(not(feature = "legacy-typed-trees"))]
pub(crate) fn published_target(
    _artifact: PublishedPsi,
    _checked: &compile_product::CompletedProductSource,
    _target: &str,
    _subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    Err(vec![Diagnostic::error(
        "source-free side-table publication does not retain legacy TypedTrees publication state",
    )])
}

#[cfg(feature = "legacy-typed-trees")]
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
            checked.terminal_publication.accepted()?.source(),
            &checked.grants,
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_product::ProductSourceInputs;
    use crate::representations::source_inputs::SourceMap;
    use crate::{ParsedStageSources, StageSource};
    use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use std::path::Path;
    use std::sync::Arc;

    fn parse_standalone_stage(source_text: &str) -> ParsedStageSources {
        let package = PackageKeyIdentity::from_digest([0x71; 32]).expect("fixture package key");
        let mut files = SourceMap::default();
        let root_id = files
            .add_checked_instance(
                Path::new("driver_cutover").join("main.omg"),
                source_text,
                "driver_cutover".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        ParsedStageSources::parse(Arc::new(files), vec![root_id], vec![])
            .expect("parse standalone fixture")
    }

    fn standalone_product_inputs() -> ProductSourceInputs<'static> {
        ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: None,
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 64,
            automatic_discharge: crate::AutomaticDischargeMode::Default,
        }
    }

    #[test]
    fn publish_stage_routes_standalone_build_and_inspection_via_side_tables() {
        let source_text = "\
machine helper(value: u64) -> u64 requires value < 1000u64 { value + 1u64 }
machine main() -> u64 { helper(41u64) }
";
        let parsed = parse_standalone_stage(source_text);
        let stage = StageSource {
            parsed: Box::new(parsed.clone()),
            product: standalone_product_inputs(),
        };
        let mut stats = frontend_stats::FrontendStageStats::default();
        let mut advisories = Vec::new();
        let mut usage = crate::DeclarationUsageAdvisories::default();
        let mut accounting = Default::default();
        let mut timings = CompileTimings::default();

        let (psi, completed) = publish_stage_with_typing_and_stats(
            stage,
            None,
            ProductEntry::BuildBindings,
            Some(&mut advisories),
            Some(&mut usage),
            &mut accounting,
            &mut timings,
            Some(&mut stats),
        )
        .expect("standalone publish_stage must succeed via side-table fast path");

        assert!(
            completed
                .terminal_publication()
                .side_table_stats()
                .is_some(),
            "eligible standalone publish_stage must route through side-table publication"
        );
        assert!(
            !psi.to_bytes().is_empty(),
            "published Psi carries sealed bytes"
        );
        assert!(
            stats.resolved.symbol_count > 0 && stats.typed.expression_count > 0,
            "side-table stats populated"
        );
        completed
            .admit_dependency_uses()
            .expect("standalone admission");
        #[cfg(feature = "legacy-typed-trees")]
        assert!(completed.terminal_publication().accepted().is_err());
        assert!(published_target(psi, &completed, "linux_x86_64", None).is_err());

        let inspection_stage = StageSource {
            parsed: Box::new(parsed),
            product: standalone_product_inputs(),
        };
        let (inspected_psi, inspected_completed) = publish_stage(
            inspection_stage,
            ProductEntry::Inspection("helper"),
            None,
            None,
            &mut accounting,
            &mut timings,
        )
        .expect("standalone inspection publish_stage must succeed via side-table fast path");
        assert!(
            inspected_completed
                .terminal_publication()
                .side_table_stats()
                .is_some()
        );
        assert!(!inspected_psi.to_bytes().is_empty());
    }

    #[test]
    fn direct_portable_check_and_publication_require_a_proved_result() {
        let stage = |text| StageSource {
            parsed: Box::new(parse_standalone_stage(text)),
            product: standalone_product_inputs(),
        };
        let proved = "machine main() -> u64 ensures result == 42 { 42 }";
        let unproved = "machine main() -> u64 ensures result == 42 { 43 }";
        let mut timings = CompileTimings::enabled();
        crate::check(stage(proved), &mut timings).expect("proved result");
        assert!(
            timings
                .phases()
                .iter()
                .any(|row| row.phase == stages::EMIT_PSI.label())
        );
        let artifact = crate::compile(stage(proved), None).expect("publish proved result");
        assert!(!artifact.to_bytes().is_empty());
        assert!(crate::check(stage(unproved), &mut CompileTimings::default()).is_err());
        assert!(crate::compile(stage(unproved), None).is_err());
    }

    #[test]
    fn standalone_side_table_check_and_modular_publication_skip_legacy_typed_trees() {
        let source_text = "machine main() -> u64 { 42 }\n";
        let parsed = parse_standalone_stage(source_text);
        let stage = StageSource {
            parsed: Box::new(parsed),
            product: standalone_product_inputs(),
        };
        assert!(side_table_pipeline::SideTablePipelineRequest::is_stage_source_eligible(&stage));

        let mut timings = CompileTimings::default();
        let checked = side_table_pipeline::SideTablePipelineRequest::check_stage_source(
            &stage,
            None,
            None,
            &mut timings,
        )
        .expect("side-table check_stage_source succeeds");
        assert!(checked.stats.resolved.symbol_count > 0);
        assert!(checked.stats.lowered_psi.machine_count > 0);

        let modular = side_table_pipeline::SideTablePipelineRequest::publish_stage_modular_psi(
            &stage,
            None,
            None,
            &mut timings,
        )
        .expect("side-table publish_stage_modular_psi succeeds");
        assert!(modular.modular_bytes.starts_with(b"PSIMOD\0\0"));
        let aligned_policy = terminal_codec::InterfaceSummaryTrustPolicy::authorize_exact(
            modular.aligned_summaries.trusted_artifact(),
        );
        let view = modular
            .open_aligned_view(&aligned_policy)
            .expect("open 64-byte-aligned Section 6 summary view");
        assert!(!view.is_empty());
    }

    #[test]
    fn admit_tests_via_side_tables_discovers_and_filters_without_typed_trees() {
        let source_text = "\
machine test_ok() -> u64 { 7u64 }
machine helper(value: u64) -> u64 { value }
machine main() -> u64 { test_ok() }
";
        let parsed = parse_standalone_stage(source_text);
        let stage = StageSource {
            parsed: Box::new(parsed),
            product: standalone_product_inputs(),
        };
        let mut timings = CompileTimings::default();
        let discovered =
            ProductSourceInputs::admit_tests_via_side_tables(&stage, Some("test_"), &mut timings)
                .expect("side-table test discovery succeeds");
        assert_eq!(discovered.len(), 1);
        assert_eq!(discovered[0].name, "test_ok");

        // Negative twin: non-matching prefix discovers zero tests.
        let unmatched = ProductSourceInputs::admit_tests_via_side_tables(
            &stage,
            Some("missing_prefix_"),
            &mut timings,
        )
        .expect("non-matching prefix succeeds with empty discovery");
        assert!(unmatched.is_empty());
    }
}
