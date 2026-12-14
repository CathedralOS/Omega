// We test source-closure graph state transitions, ceiling enforcement, adapter
// failure context, and resumed role/alias/conflict/cycle checks using explicit
// graph inputs.

use super::*;
use crate::declarations::PackageName;
use crate::declarations::dependencies::read::DependencyProjections;
use build_consent::source_acquisition::{ExternalSourceContext, LocalSourceLimits};

fn source(name: &str, product: &[&str], build: &[&str]) -> PackageSourceCustody {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../tests/fixtures/build/pass/separate_build_product_imports_exit");
    let acquired = crate::resolution::source::AcquiredBuildSource::capture_local(
        &root,
        LocalSourceLimits::default(),
        ExternalSourceContext::derive(b"graph-state-test"),
    )
    .unwrap();
    let captured = acquired.source_capture();
    let lineage = build_consent::source_acquisition::SourceLineage::ExternalLocal(
        build_consent::source_acquisition::ExternalLocalLineage::from_canonical_path(
            captured.canonical_live_root().to_str().unwrap().to_owned(),
            ExternalSourceContext::derive(b"graph-state-test"),
        )
        .unwrap(),
    );
    let requests = |names: &[&str]| {
        names
            .iter()
            .map(|name| DependencySourceRequest::Path {
                explicit_alias: None,
                location: (*name).to_owned(),
            })
            .collect::<Vec<_>>()
            .into()
    };
    PackageSourceCustody::from_resolved_parts(
        PackageKey::new(PackageName::parse(name).unwrap(), lineage),
        BuildDeclarationKind::Package,
        build_consent::source_acquisition::ImmutableSourceResolution::external_local(
            build_consent::source_acquisition::SourceContentDigest::derive(
                captured.normalized().content_identity.as_bytes(),
            ),
        ),
        crate::resolution::source::PackageSourceMaterialization::from_local(captured.normalized()),
        captured.canonical_live_root().to_path_buf(),
        crate::resolution::source::PackageSourceNavigation::Root,
        crate::resolution::source::PackageSourceSelectionEvidence::Root,
        LocalSourceLimits::default(),
        DependencyProjections::new(requests(product), requests(build)),
    )
}

fn begin(
    root: PackageSourceCustody,
    limits: PackageSourceClosureLimits,
) -> Result<SourceClosureStep, PackageSourceClosureResolutionError<String>> {
    begin_source_closure(
        PackageRootSourceRequest::ExternalLocal {
            requested_root: root.snapshot_root().to_path_buf(),
            source_context: ExternalSourceContext::derive(b"graph-state-test"),
        },
        root,
        limits,
    )
}

fn request(step: SourceClosureStep) -> PendingSourceResolution {
    match step {
        SourceClosureStep::Request(request) => request,
        SourceClosureStep::Complete(_) => panic!("outstanding request was skipped"),
    }
}

#[test]
fn suspended_requests_retain_scope_order_and_shared_custody() {
    let first =
        request(begin(source("root", &["shared"], &["shared"]), Default::default()).unwrap());
    assert_eq!(first.requester().key().name().as_str(), "root");
    assert_eq!(first.purpose, DependencyPurpose::Product);
    assert_eq!(first.dependency_index, 0);
    let shared = source("shared", &["leaf"], &[]);
    let second = request(first.complete::<String>(shared.clone()).unwrap());
    assert_eq!(second.purpose, DependencyPurpose::Build);
    assert_eq!(second.dependency_index, 0);
    let third = request(second.complete::<String>(shared).unwrap());
    assert_eq!(third.requester().key().name().as_str(), "shared");
    let completed = third.complete::<String>(source("leaf", &[], &[])).unwrap();
    let SourceClosureStep::Complete(closure) = completed else {
        panic!("closure did not join");
    };
    assert_eq!(closure.graph().packages().len(), 3);
    assert_eq!(closure.source_requests().dependencies().count(), 3);
}

#[test]
fn wide_closure_reaches_the_canonical_subject_with_default_limits() {
    use crate::resolution::graph::CanonicalSourceClosureSubject;

    let names: Vec<_> = (0..1024).map(|i| format!("leaf_{i}")).collect();
    let paths: Vec<_> = names.iter().map(String::as_str).collect();
    let mut step = begin(source("root", &paths, &[]), Default::default()).unwrap();
    for name in paths {
        step = request(step)
            .complete::<String>(source(name, &[], &[]))
            .unwrap();
    }
    let SourceClosureStep::Complete(closure) = step else {
        panic!("wide closure did not join");
    };
    let target = closure.for_exact_target(target::TargetProfile::LinuxX64);
    let subject =
        CanonicalSourceClosureSubject::from_resolved(&target, Default::default()).unwrap();
    assert_eq!(subject.packages().len(), names.len() + 1);
}

#[test]
fn request_limits_are_checked_before_issuing_work() {
    let limits = PackageSourceClosureLimits {
        max_packages: 0,
        ..Default::default()
    };
    assert!(matches!(
        begin(source("root", &[], &[]), limits),
        Err(PackageSourceClosureResolutionError::LimitExceeded {
            kind: PackageSourceClosureLimitKind::Packages,
            limit: 0,
        })
    ));
    let limits = PackageSourceClosureLimits {
        max_dependency_requests: 1,
        ..Default::default()
    };
    let first = request(begin(source("root", &["one", "two"], &[]), limits).unwrap());
    let error = first
        .complete::<String>(source("one", &[], &[]))
        .err()
        .expect("second request exceeds ceiling");
    assert!(matches!(
        error,
        PackageSourceClosureResolutionError::LimitExceeded {
            kind: PackageSourceClosureLimitKind::DependencyRequests,
            limit: 1,
        }
    ));
    let limits = PackageSourceClosureLimits {
        max_depth: 0,
        ..Default::default()
    };
    assert!(matches!(
        begin(source("root", &["one"], &[]), limits),
        Err(PackageSourceClosureResolutionError::LimitExceeded {
            kind: PackageSourceClosureLimitKind::Depth,
            limit: 0,
        })
    ));
}

#[test]
fn adapter_failure_retains_the_exact_outstanding_occurrence() {
    let first = request(begin(source("root", &[], &["helper"]), Default::default()).unwrap());
    let error = first.fail("acquisition refused".to_owned());
    let PackageSourceClosureResolutionError::Adapter {
        requester,
        purpose,
        dependency_index,
        request,
        error,
    } = error
    else {
        panic!("adapter context was discarded");
    };
    assert_eq!(requester.name().as_str(), "root");
    assert_eq!(purpose, DependencyPurpose::Build);
    assert_eq!(dependency_index, 0);
    assert!(
        matches!(request, DependencySourceRequest::Path { location, .. } if location == "helper")
    );
    assert_eq!(error, "acquisition refused");
}

#[test]
fn resumed_sources_keep_role_alias_conflict_and_cycle_checks() {
    let first = request(begin(source("root", &["one"], &[]), Default::default()).unwrap());
    let mut application = source("one", &[], &[]);
    application = PackageSourceCustody::from_resolved_parts(
        application.key().clone(),
        BuildDeclarationKind::Application,
        application.resolution().clone(),
        application.materialization().clone(),
        application.snapshot_root().to_path_buf(),
        application.navigation().clone(),
        application.selection_evidence().clone(),
        application.source_limits(),
        application.dependency_projections().clone(),
    );
    assert!(matches!(
        first.complete::<String>(application),
        Err(PackageSourceClosureResolutionError::InvalidDependencyRole { .. })
    ));

    let first = request(begin(source("root", &["same", "same"], &[]), Default::default()).unwrap());
    let second = request(first.complete::<String>(source("same", &[], &[])).unwrap());
    assert!(matches!(
        second.complete::<String>(source("same", &[], &[])),
        Err(PackageSourceClosureResolutionError::InvalidAliases { .. })
    ));

    let root = source("root", &["child"], &[]);
    let first = request(begin(root.clone(), Default::default()).unwrap());
    let second = request(
        first
            .complete::<String>(source("child", &["root"], &[]))
            .unwrap(),
    );
    assert!(matches!(
        second.complete::<String>(root),
        Err(PackageSourceClosureResolutionError::InvalidClosure { .. })
    ));

    let first =
        request(begin(source("root", &["shared"], &["shared"]), Default::default()).unwrap());
    let second = request(
        first
            .complete::<String>(source("shared", &[], &[]))
            .unwrap(),
    );
    let Err(PackageSourceClosureResolutionError::ConflictingCustody { conflicts }) =
        second.complete::<String>(source("shared", &["different"], &[]))
    else {
        panic!("expected conflicting custody");
    };
    assert_eq!(conflicts.len(), 1);
    assert_eq!(conflicts[0].candidates.len(), 2);
    assert_eq!(conflicts[0].candidates[0].requesting_paths.len(), 1);
    assert_eq!(
        conflicts[0].candidates[0].requesting_paths[0].steps()[0]
            .target()
            .name()
            .as_str(),
        "shared"
    );
    assert_eq!(conflicts[0].candidates[1].requesting_paths.len(), 1);
}

#[test]
fn dependency_path_resolves_root_leaf_and_absent_packages() {
    let root = source("root", &["shared"], &["shared"]);
    let shared = source("shared", &["leaf"], &[]);
    let leaf = source("leaf", &[], &[]);
    let absent = source("absent", &[], &[]);
    let first = request(begin(root.clone(), Default::default()).unwrap());
    let second = request(first.complete::<String>(shared.clone()).unwrap());
    let third = request(second.complete::<String>(shared.clone()).unwrap());
    let SourceClosureStep::Complete(closure) = third.complete::<String>(leaf.clone()).unwrap()
    else {
        panic!("closure did not join");
    };

    let root_path = closure.dependency_path(root.key()).unwrap();
    assert_eq!(root_path.root(), root.key());
    assert!(root_path.steps().is_empty());

    let leaf_path = closure.dependency_path(leaf.key()).unwrap();
    assert_eq!(leaf_path.root(), root.key());
    assert_eq!(leaf_path.steps().len(), 2);
    assert_eq!(leaf_path.steps()[0].target(), shared.key());
    assert_eq!(leaf_path.steps()[1].target(), leaf.key());

    assert!(closure.dependency_path(absent.key()).is_none());
}
