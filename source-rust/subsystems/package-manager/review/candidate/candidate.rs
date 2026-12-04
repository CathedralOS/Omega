//! Review the packages in one resolved source closure. The first pass discovers consumer
//! bindings and the second records evidence against those bindings. Both share the same accounting.

mod custody;
mod error;
mod occurrences;
mod review_set;
mod semantic_bindings;

pub(crate) use custody::verify_transitive_source_custody;
pub use error::{CompileResolvedPackageReviewCause, CompileResolvedPackageReviewsError};
pub use review_set::PackageSourceVerificationPhase;
pub(crate) use review_set::{CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet};
pub(crate) use semantic_bindings::ConsumerScopedSemanticBindingReviewInput;

use crate::resolution::graph::CanonicalSourceClosureSubject;
use package_compilation::build_execution::BuildSnapshotRequest;

use crate::build_session::PackageBuildSession;
use crate::resolution::graph::ExactTargetPackageSourceClosure;
use crate::review::timings;
use occurrences::{PackageReviewPass, RetainedPackageReviews};
use semantic_bindings::{candidate_semantic_binding_inputs, semantic_bindings_by_consumer};

pub(crate) use crate::build_session::PackageSourceBindings;

#[derive(Clone, Copy)]
pub(crate) struct CandidateReview<'request, 'closure> {
    pub target_closure: &'request ExactTargetPackageSourceClosure<'closure>,
    pub root_build_snapshot: Option<&'request BuildSnapshotRequest>,
}

pub(crate) fn review_resolved_packages(
    candidate: CandidateReview<'_, '_>,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<CompilerIssuedPackageReviewSet, CompileResolvedPackageReviewsError> {
    session.require_open()?;
    let result = review_candidate(candidate, source_bindings, builds);
    let accounting = match &result {
        Ok(compiled) => compiled.source_completion_accounting(),
        Err(error) => error
            .source_completion_accounting()
            .cloned()
            .unwrap_or_default(),
    };
    session.record_source_completion(accounting);
    result.map(|compiled| compiled.reviews)
}

fn review_candidate(
    candidate: CandidateReview<'_, '_>,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let CandidateReview {
        target_closure,
        root_build_snapshot,
    } = candidate;
    let _requested = timings::requested(source_bindings.collect_timings);
    let _stage = timings::stage("candidate_compilation");
    source_bindings.size_for(target_closure.source_closure());
    let preliminary = {
        let _pass = timings::subject_stage(|| {
            format!(
                "review_pass discovery root={}",
                target_closure
                    .source_closure()
                    .graph()
                    .root()
                    .name()
                    .as_str()
            )
        });
        note_pass_accounting("discovery", || {
            review_pass(
                target_closure,
                &[],
                root_build_snapshot,
                None,
                source_bindings,
                builds,
            )
        })?
    };
    let accounting = preliminary.source_completion_accounting();
    let discovered = candidate_semantic_binding_inputs(
        &preliminary.reviews,
        target_closure.source_closure().graph().root(),
    )
    .map_err(|error| error.with_source_completion_accounting(accounting.clone()))?;
    if discovered.is_empty() {
        return Ok(preliminary);
    }
    let _pass = timings::subject_stage(|| {
        format!(
            "review_pass bound root={} discovered_bindings={}",
            target_closure
                .source_closure()
                .graph()
                .root()
                .name()
                .as_str(),
            discovered.len()
        )
    });
    note_pass_accounting("bound", || {
        review_pass(
            target_closure,
            &discovered,
            root_build_snapshot,
            Some(preliminary),
            source_bindings,
            builds,
        )
    })
    .map_err(|error| error.with_source_completion_accounting(accounting))
}

fn note_pass_accounting(
    pass: &'static str,
    run: impl FnOnce() -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError>,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let result = run()?;
    let occurrences = result.occurrences.len();
    let carried = result.carried;
    timings::note(|| format!("review_pass {pass} occurrences={occurrences} carried={carried}"));
    Ok(result)
}

fn review_pass(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
    bindings: &[ConsumerScopedSemanticBindingReviewInput],
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    prior: Option<RetainedPackageReviews>,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let closure = target_closure.source_closure();
    let execution_profile = target::TargetProfile::host_if_supported();
    let source = CanonicalSourceClosureSubject::from_resolved(target_closure, Default::default())
        .map_err(|error| {
        CompileResolvedPackageReviewsError::new(
            crate::review::CompileResolvedPackageReviewCause::Projection {
                package: closure.graph().root().clone(),
                diagnostics: vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid),
                ],
            },
        )
    })?;
    let roster = crate::lock::PackageOccurrenceRoster::derive(&source).map_err(|error| {
        CompileResolvedPackageReviewsError::new(
            crate::review::CompileResolvedPackageReviewCause::Projection {
                package: closure.graph().root().clone(),
                diagnostics: vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid),
                ],
            },
        )
    })?;
    let bindings =
        semantic_bindings_by_consumer(target_closure, execution_profile, &roster, bindings)?;
    let plan = PackageReviewPass::admit(
        target_closure,
        execution_profile,
        &roster,
        &bindings,
        root_build_snapshot,
    )?;
    plan.review(source_bindings, builds, prior)
}

pub(crate) fn build_observation_commitment(
    summary: &package_compilation::build_execution::BuildObservationSummary,
) -> [u8; 32] {
    summary.identity().digest()
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::path::Path;

    #[test]
    fn bound_pass_moves_an_unchanged_occurrences_canonical_rows() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        package_compilation::toolchain_library::configure(&repository.join("source/library"))
            .unwrap();
        let entry = repository.join("source-rust/subsystems/compiler/tests/fixtures/build/pass/acquired_generator_completed_output_set/generator/main.omg");
        let profile = target::TargetProfile::host_if_supported().unwrap();
        let preparation =
            crate::dependencies::begin_local_project_preparation(&entry, &[profile], true).unwrap();
        let workspace = TemporaryDirectory::create("carry-package-review", false).unwrap();
        let mut session = PackageBuildSession::create(workspace.path()).unwrap();
        let project = crate::project::resolve_build_sources(
            &mut session,
            preparation.acquire_root().unwrap(),
            &mut preparation.source_acquisitions().unwrap(),
            Default::default(),
        )
        .unwrap();
        let closure = project.sources.into_source_closure();
        let target = closure.for_exact_target(profile);
        let mut bindings = PackageSourceBindings::default();
        bindings.size_for(&closure);
        let mut pass =
            |prior| review_pass(&target, &[], None, prior, &mut bindings, &project.builds);
        let preliminary = pass(None).unwrap();
        let [review] = preliminary.reviews.reviews() else {
            panic!("expected one package review");
        };
        assert!(!review.policy_rows.is_empty());
        let rows = review.policy_rows.as_ptr();
        let charge = preliminary.occurrences[0].policy_canonical_bytes;
        let bound = pass(Some(preliminary)).unwrap();
        assert_eq!(bound.carried, 1);
        assert_eq!(bound.reviews.reviews()[0].policy_rows.as_ptr(), rows);
        assert_eq!(bound.occurrences[0].policy_canonical_bytes, charge);
        session.close().unwrap();
    }

    #[test]
    fn package_review_retains_const_generic_provider_methods_and_omits_unreached_templates() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        package_compilation::toolchain_library::configure(&repository.join("source/library"))
            .unwrap();
        let profile = target::TargetProfile::host_if_supported().unwrap();
        let workspace = TemporaryDirectory::create("generic-provider-review", false).unwrap();
        let package_root = workspace.path().join("pkg");
        std::fs::create_dir_all(&package_root).unwrap();
        let build_source = format!(
            r#"use main.omg as lib;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "generic_provider" }};
    Build::select_provider::<|lib|::BufferIo, |lib|::FixedBufferIo>(builder, {});
}}"#,
            profile.target_name()
        );
        std::fs::write(package_root.join("build.omg"), build_source).unwrap();
        std::fs::write(
            package_root.join("main.omg"),
            r#"public boundary trait BufferIo {
    machine ping() -> u64 reaches none;
    machine send_fixed<const Count: u64>(bytes: @[u8; Count]) -> u64
    requires Count > 0
    reaches none;
    machine send_unused<const Count: u64>(bytes: @[u8; Count]) -> u64
    requires Count > 0
    reaches none;
}

public FixedBufferIo satisfies BufferIo {
    machine ping() -> u64 reaches none {
        1u64
    }

    machine send_fixed<const Count: u64>(bytes: @[u8; Count]) -> u64
    requires Count > 0
    reaches none {
        bytes[0] as u64
    }

    machine send_unused<const Count: u64>(bytes: @[u8; Count]) -> u64
    requires Count > 0
    reaches none {
        bytes[0] as u64
    }
}

public machine exercise() -> u64 reaches BufferIo {
    let _p: u64 = BufferIo::ping();
    let buf: [u8; 4] = [7u8, 0u8, 0u8, 0u8];
    BufferIo::send_fixed::<4>(@buf)
}
"#,
        )
        .unwrap();
        let entry = package_root.join("build.omg");
        let preparation =
            crate::dependencies::begin_local_project_preparation(&entry, &[profile], true).unwrap();
        let session_root = workspace.path().join("session");
        std::fs::create_dir_all(&session_root).unwrap();
        let mut session = PackageBuildSession::create(&session_root).unwrap();
        let project = crate::project::resolve_build_sources(
            &mut session,
            preparation.acquire_root().unwrap(),
            &mut preparation.source_acquisitions().unwrap(),
            Default::default(),
        )
        .unwrap();
        let closure = project.sources.into_source_closure();
        let target = closure.for_exact_target(profile);
        let mut bindings = PackageSourceBindings::default();
        bindings.size_for(&closure);
        let reviewed =
            review_pass(&target, &[], None, None, &mut bindings, &project.builds).unwrap();
        let [review] = reviewed.reviews.reviews() else {
            panic!("expected one package review");
        };
        let plans = review.policy.selected_providers().plans();
        assert_eq!(plans.len(), 1);
        let method_names: Vec<&str> = plans[0]
            .methods()
            .iter()
            .map(|method| method.name())
            .collect();
        assert!(method_names.contains(&"ping"), "{method_names:?}");
        assert!(method_names.contains(&"send_fixed"), "{method_names:?}");
        assert!(
            !method_names.contains(&"send_unused"),
            "unreached generic template should be omitted: {method_names:?}"
        );
        session.close().unwrap();
    }
}
