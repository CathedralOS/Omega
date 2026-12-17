//! Review the packages in one resolved source closure. The first pass discovers consumer
//! bindings and the second records evidence against those bindings. Both share the same accounting.

mod bundled_review_store;
mod custody;
mod error;
mod occurrences;
mod review_set;
mod semantic_bindings;

pub(crate) use bundled_review_store::{
    clear_in_process_bundled_reviews, evaluated_build_product_digest,
    is_eligible_bundled_review_evaluated,
};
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
    let result = review_candidate(candidate, session, source_bindings, builds);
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
    session: &mut PackageBuildSession,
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
    let roster = derive_pass_roster(target_closure)?;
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
            review_pass_with_roster(
                target_closure,
                &roster,
                &[],
                root_build_snapshot,
                None,
                true,
                session,
                source_bindings,
                builds,
            )
        })?
    };
    let discovered = candidate_semantic_binding_inputs(
        &preliminary.reviews,
        target_closure.source_closure().graph().root(),
    )
    .map_err(|error| {
        error.with_source_completion_accounting(preliminary.source_completion_accounting())
    })?;
    if discovered.is_empty() {
        return Ok(preliminary);
    }
    let accounting = preliminary.source_completion_accounting();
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
        review_pass_with_roster(
            target_closure,
            &roster,
            &discovered,
            root_build_snapshot,
            Some(preliminary),
            false,
            session,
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
    let reused_source = result.reused_source;
    timings::note(|| {
        format!(
            "review_pass {pass} occurrences={occurrences} carried={carried} reused_source={reused_source}"
        )
    });
    Ok(result)
}

fn derive_pass_roster(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
) -> Result<crate::lock::PackageOccurrenceRoster, CompileResolvedPackageReviewsError> {
    let closure = target_closure.source_closure();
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
    crate::lock::PackageOccurrenceRoster::derive(&source).map_err(|error| {
        CompileResolvedPackageReviewsError::new(
            crate::review::CompileResolvedPackageReviewCause::Projection {
                package: closure.graph().root().clone(),
                diagnostics: vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid),
                ],
            },
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn review_pass_with_roster(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
    roster: &crate::lock::PackageOccurrenceRoster,
    bindings: &[ConsumerScopedSemanticBindingReviewInput],
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    prior: Option<RetainedPackageReviews>,
    retain_source_reviews: bool,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let execution_profile = target::TargetProfile::host_if_supported();
    let bindings =
        semantic_bindings_by_consumer(target_closure, execution_profile, roster, bindings)?;
    let plan = PackageReviewPass::admit(
        target_closure,
        execution_profile,
        roster,
        &bindings,
        root_build_snapshot,
    )?;
    plan.review(
        session,
        source_bindings,
        builds,
        prior,
        retain_source_reviews,
    )
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
#[allow(clippy::too_many_arguments)]
fn review_pass(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
    bindings: &[ConsumerScopedSemanticBindingReviewInput],
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    prior: Option<RetainedPackageReviews>,
    retain_source_reviews: bool,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let roster = derive_pass_roster(target_closure)?;
    review_pass_with_roster(
        target_closure,
        &roster,
        bindings,
        root_build_snapshot,
        prior,
        retain_source_reviews,
        session,
        source_bindings,
        builds,
    )
}

pub(crate) fn build_observation_commitment(
    summary: &package_compilation::build_execution::BuildObservationSummary,
) -> [u8; 32] {
    summary.identity().digest()
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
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
        let mut pass = |prior| {
            review_pass(
                &target,
                &[],
                None,
                prior,
                false,
                &mut session,
                &mut bindings,
                &project.builds,
            )
        };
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
        let reviewed = review_pass(
            &target,
            &[],
            None,
            None,
            false,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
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

    #[test]
    fn bound_pass_reuses_checked_source_when_semantic_bindings_change() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        package_compilation::toolchain_library::configure(&repository.join("source/library"))
            .unwrap();
        let profile = target::TargetProfile::host_if_supported().unwrap();
        let workspace = TemporaryDirectory::create("reuse-checked-source-review", false).unwrap();
        let package_root = workspace.path().join("pkg");
        std::fs::create_dir_all(&package_root).unwrap();
        let build_source = format!(
            r#"use {{omega}}/language/core/process/process_exit.omg as process;
use main.omg as lib;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "exit_provider" }};
    Build::select_provider::<|process|::ProcessExit, |lib|::NativeProcessExit>(builder, {});
}}"#,
            profile.target_name()
        );
        std::fs::write(package_root.join("build.omg"), build_source).unwrap();
        std::fs::write(
            package_root.join("main.omg"),
            r#"use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg as exit_primitive;

public NativeProcessExit satisfies |process_exit|::ProcessExit {
    machine exit_process(return_code: i32) -> |never|::Never
    reaches |process_exit|::ProcessExit {
        |exit_primitive|::ProcessExitPrimitive(return_code);
    }
}

public machine exercise(code: i32) -> |never|::Never reaches |process_exit|::ProcessExit {
    |process_exit|::ProcessExit::exit_process(code)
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

        let preliminary = review_pass(
            &target,
            &[],
            None,
            None,
            true,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        let discovered =
            candidate_semantic_binding_inputs(&preliminary.reviews, closure.graph().root())
                .unwrap();
        assert_eq!(discovered.len(), 1);
        assert!(preliminary.occurrences[0].retained_source.is_some());
        assert!(preliminary.occurrences[0].retained_product.is_some());

        // Negative control: rebinding a settled Product across a different
        // compilation purpose refuses fail-closed.
        let mismatched_purpose_inputs = preliminary.occurrences[0]
            .inputs
            .clone()
            .with_compilation_purpose(
                package_compilation::build_declarations::DependencyPurpose::Build,
            )
            .unwrap();
        let mut probe_product = project
            .builds
            .product(&preliminary.occurrences[0].inputs, &mut session)
            .unwrap();
        assert!(
            probe_product
                .rebind_package_inputs(mismatched_purpose_inputs)
                .is_err()
        );

        let bound = review_pass(
            &target,
            &discovered,
            None,
            Some(preliminary),
            false,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        assert_eq!(bound.carried, 0);
        assert_eq!(bound.reused_source, 1);
        assert!(bound.occurrences[0].retained_source.is_none());
        assert!(bound.occurrences[0].retained_product.is_none());

        let fresh_bound = review_pass(
            &target,
            &discovered,
            None,
            None,
            false,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        assert_eq!(bound.reviews, fresh_bound.reviews);
        assert_eq!(
            format!("{:?}", bound.source_completion_accounting()),
            format!("{:?}", fresh_bound.source_completion_accounting())
        );

        // Non-root dependencies carry permission-free semantic bindings in the
        // bound pass; verify that reusing both the checked source and native
        // provider review matches a fresh compilation bit-for-bit.
        let cleared_bindings: Vec<_> = discovered
            .iter()
            .map(|input| {
                let binding = input
                    .binding()
                    .clone()
                    .with_terminal_authority_permissions(
                        Vec::new(),
                        &terminal_psi::TerminalIdentityTable::from(vec![String::new()]),
                    )
                    .unwrap();
                ConsumerScopedSemanticBindingReviewInput::new(
                    input.consumer().clone(),
                    input.checked_context(),
                    binding,
                )
            })
            .collect();
        let preliminary_for_cleared = review_pass(
            &target,
            &[],
            None,
            None,
            true,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        let bound_cleared = review_pass(
            &target,
            &cleared_bindings,
            None,
            Some(preliminary_for_cleared),
            false,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        assert_eq!(bound_cleared.carried, 0);
        assert_eq!(bound_cleared.reused_source, 1);
        let fresh_cleared = review_pass(
            &target,
            &cleared_bindings,
            None,
            None,
            false,
            &mut session,
            &mut bindings,
            &project.builds,
        )
        .unwrap();
        assert_eq!(bound_cleared.reviews, fresh_cleared.reviews);
        assert_eq!(
            format!("{:?}", bound_cleared.source_completion_accounting()),
            format!("{:?}", fresh_cleared.source_completion_accounting())
        );
        session.close().unwrap();
    }
}
