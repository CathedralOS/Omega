// Compares executed dependency graphs and Build activations against retained lock subjects without performing source acquisition.

use crate::declarations::PackageKey;
use crate::declarations::dependencies::read::{DependencyPurpose, DependencySourceRequest};
use crate::resolution::graph::{
    CanonicalDependencySourceSelection, CanonicalRootSourceRequest, CanonicalSourceClosureSubject,
    CanonicalSourceClosureSubjectError, CanonicalSourceClosureSubjectLimits,
    PackageRootSourceRequest, ResolvedPackageSourceClosure, ResolvedSourceIdentity,
};
use crate::resolution::source::PackageSourceCustody;

pub(crate) fn admit_locked_source_request(
    subject: &CanonicalSourceClosureSubject,
    pending: &super::reconcile::PendingSourceResolution,
) -> Result<(), AcceptedSourceError> {
    let (graph, package_index) = subject
        .execution_source_graphs()
        .find_map(|graph| {
            ResolvedSourceIdentity::index_in(graph.packages(), pending.requester().key())
                .map(|index| (graph, index))
        })
        .ok_or_else(|| {
            AcceptedSourceError::mismatch(
                pending.requester().key(),
                "requester is absent from locked graph",
            )
        })?;
    edge(
        graph,
        package_index,
        pending.requester(),
        pending.purpose(),
        pending.dependency_index(),
        pending.source(),
        std::ptr::eq(graph, subject) && allows_mutable_root(subject),
    )?;
    Ok(())
}

fn allows_mutable_root(subject: &CanonicalSourceClosureSubject) -> bool {
    matches!(
        subject.root().request(),
        CanonicalRootSourceRequest::ExternalLocal { .. }
    )
}

pub(crate) fn admit_locked_issued_source_request(
    subject: &CanonicalSourceClosureSubject,
    origin: crate::resolution::source::SourceAcquisitionOrigin<'_>,
    purpose: DependencyPurpose,
    ordinal: usize,
    request: &DependencySourceRequest,
) -> Result<(), String> {
    let mut matching = subject
        .execution_source_graphs()
        .flat_map(|graph| {
            graph
                .packages()
                .iter()
                .enumerate()
                .map(move |(index, package)| (graph, index, package))
        })
        .filter(|(graph, index, package)| {
            package.key().source_lineage() == origin.lineage
                && &graph.package_navigations[*index] == origin.navigation
        });
    // A requesting source absent from every execution graph's package list can still be a
    // catalog-only observer (e.g. a workspace root), which is admitted only for `Build`
    // requests matching its recorded catalog dependency entry.
    let Some((graph, _, expected)) = matching.next() else {
        let mut saw_observer = false;
        let mut matched = false;
        for dependency in subject.catalog_dependencies() {
            if dependency.observer.lineage() == origin.lineage
                && dependency.observer.navigation() == origin.navigation
            {
                saw_observer = true;
                if dependency.observer.resolution() != origin.resolution {
                    return Err(
                        "catalog execution request differs from its locked source occurrence"
                            .into(),
                    );
                }
                if purpose == DependencyPurpose::Build
                    && dependency.purpose == purpose
                    && dependency.ordinal == ordinal
                    && &dependency.request == request
                {
                    matched = true;
                }
            }
        }
        if !saw_observer {
            return Err("requesting source is absent from locked graph".into());
        }
        if !matched {
            return Err(
                "catalog execution request differs from its locked source occurrence".into(),
            );
        }
        return Ok(());
    };
    if matching.any(|(_, _, package)| package != expected) {
        return Err("locked graph has multiple package owners for requesting source".into());
    }
    let mutable_root = std::ptr::eq(graph, subject)
        && expected.key() == subject.root().selected().key()
        && allows_mutable_root(subject);
    if !mutable_root && expected.resolution() != origin.resolution {
        return Err("requesting source immutable content differs from locked graph".into());
    }
    checked_request(graph, expected.key(), purpose, ordinal, request)
        .map(|_| ())
        .map_err(|error| error.to_string())
}

// The compile route runs a package's Build only for source the lock accepted.
// A source the lock records under the same lineage and navigation but with other
// content is stale; one the lock never recorded was never reviewed. Both refuse
// before the Build executes, so an edited or switched Build cannot run its
// effects ahead of the refusal ([acceptance](wiki/spec/packages/acceptance.md)).
pub(crate) fn admit_locked_build_activation(
    subject: &CanonicalSourceClosureSubject,
    origin: crate::resolution::source::SourceAcquisitionOrigin<'_>,
) -> Result<(), String> {
    let mut recorded = None;
    for graph in subject.execution_source_graphs() {
        for (index, package) in graph.packages().iter().enumerate() {
            if package.key().source_lineage() == origin.lineage
                && &graph.package_navigations[index] == origin.navigation
            {
                if package.resolution() == origin.resolution {
                    return Ok(());
                }
                recorded = Some(package.key());
            }
        }
    }
    let stale = |package: &str, reason: &str| {
        format!(
            "accepted package `{package}` {reason}; run `omega packages update` for fresh review before compiling"
        )
    };
    Err(match recorded {
        Some(key) => stale(key.name().as_str(), "source identity changed"),
        None => stale(
            subject.root().selected().key().name().as_str(),
            "would run a Build from a source the lock does not record",
        ),
    })
}

fn checked_custody(
    subject: &CanonicalSourceClosureSubject,
    package_index: usize,
    actual: &PackageSourceCustody,
    mutable_root: bool,
) -> Result<(), AcceptedSourceError> {
    let expected = &subject.packages()[package_index];
    if actual.key() != expected.key()
        || (!mutable_root && actual.resolution() != expected.resolution())
    {
        return Err(AcceptedSourceError::mismatch(
            expected.key(),
            "fresh source key or immutable content differs",
        ));
    }
    if &subject.package_navigations[package_index] != actual.navigation() {
        return Err(AcceptedSourceError::mismatch(
            expected.key(),
            "fresh source navigation differs",
        ));
    }
    if &subject.package_dependency_projections[package_index] != actual.dependency_projections() {
        return Err(AcceptedSourceError::mismatch(
            expected.key(),
            "complete fresh dependency projection differs",
        ));
    }
    Ok(())
}

fn edge<'a>(
    subject: &'a CanonicalSourceClosureSubject,
    package_index: usize,
    requester: &PackageSourceCustody,
    purpose: DependencyPurpose,
    ordinal: usize,
    request: &DependencySourceRequest,
    mutable_root: bool,
) -> Result<&'a CanonicalDependencySourceSelection, AcceptedSourceError> {
    checked_custody(
        subject,
        package_index,
        requester,
        mutable_root && requester.key() == subject.root().selected().key(),
    )?;
    checked_request(subject, requester.key(), purpose, ordinal, request)
}

fn lookup_dependency_request_index(
    requests: &[CanonicalDependencySourceSelection],
    requester: &PackageKey,
    purpose: DependencyPurpose,
    ordinal: usize,
) -> Option<usize> {
    let compare = |edge: &CanonicalDependencySourceSelection| {
        edge.requester()
            .cmp(requester)
            .then(edge.purpose().cmp(&purpose))
            .then(edge.dependency_index().cmp(&ordinal))
    };
    let first = requests.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = requests.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&requests[last_index]) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    requests[1..last_index]
        .binary_search_by(compare)
        .ok()
        .map(|offset| offset + 1)
}

fn checked_request<'a>(
    subject: &'a CanonicalSourceClosureSubject,
    requester: &PackageKey,
    purpose: DependencyPurpose,
    ordinal: usize,
    request: &DependencySourceRequest,
) -> Result<&'a CanonicalDependencySourceSelection, AcceptedSourceError> {
    let requests = subject.dependency_requests();
    let index = lookup_dependency_request_index(requests, requester, purpose, ordinal).ok_or_else(
        || {
            AcceptedSourceError::mismatch(
                requester,
                "authored request occurrence is absent from locked graph",
            )
        },
    )?;
    let edge = &requests[index];
    if edge.request() != request {
        return Err(AcceptedSourceError::mismatch(
            requester,
            "exact authored dependency request differs",
        ));
    }
    Ok(edge)
}

fn local_root_context_matches(
    recorded: &CanonicalRootSourceRequest,
    actual: &PackageRootSourceRequest,
) -> bool {
    matches!((recorded, actual), (
        CanonicalRootSourceRequest::ExternalLocal { source_context, .. },
        PackageRootSourceRequest::ExternalLocal { source_context: actual, .. },
    ) if source_context == actual)
}

// Allows the local root's own content digest to differ from the lock while requiring every
// non-root package's resolution, navigation, projections, and requests to match exactly.
pub(crate) fn mutable_local_graph_matches(
    recorded: &CanonicalSourceClosureSubject,
    closure: &ResolvedPackageSourceClosure,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<bool, AcceptedSourceError> {
    let fresh = CanonicalSourceClosureSubject::from_resolved(
        &closure.for_exact_target(recorded.target_profile()),
        limits,
    )?;
    let root_key = recorded.root().selected().key();
    Ok(local_root_context_matches(
        recorded.root().request(),
        closure.source_requests().root().request(),
    ) && recorded.target_profile() == fresh.target_profile()
        && recorded.root_role() == fresh.root_role()
        && root_key == fresh.root().selected().key()
        && recorded.packages().len() == fresh.packages().len()
        && recorded
            .packages()
            .iter()
            .zip(fresh.packages())
            .all(|(before, after)| {
                before.key() == after.key()
                    && (before.key() == root_key || before.resolution() == after.resolution())
            })
        && recorded.package_navigations == fresh.package_navigations
        && recorded.package_dependency_projections == fresh.package_dependency_projections
        && recorded.dependency_requests() == fresh.dependency_requests()
        && recorded.catalog_dependencies() == fresh.catalog_dependencies())
}

#[derive(Debug)]
pub(crate) enum AcceptedSourceError {
    SourceMismatch {
        package: PackageKey,
        detail: &'static str,
    },
    Subject(CanonicalSourceClosureSubjectError),
}

impl AcceptedSourceError {
    fn mismatch(package: &PackageKey, detail: &'static str) -> Self {
        Self::SourceMismatch {
            package: package.clone(),
            detail,
        }
    }
}

impl From<CanonicalSourceClosureSubjectError> for AcceptedSourceError {
    fn from(error: CanonicalSourceClosureSubjectError) -> Self {
        Self::Subject(error)
    }
}

impl std::fmt::Display for AcceptedSourceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SourceMismatch { package, detail } => {
                write!(formatter, "locked source {package:?}: {detail}")
            }
            Self::Subject(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for AcceptedSourceError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::dependencies::read::{DependencyProjections, PackageSelection};
    use crate::declarations::{AliasName, BuildDeclarationKind, PackageName};
    use crate::resolution::graph::subject::{
        CanonicalCatalogDependency, CanonicalDependencySourceRequest, CanonicalRootSourceSelection,
        CanonicalSourceClosureSubjectFingerprint, CatalogObserver,
    };
    use crate::resolution::source::{PackageSourceNavigation, SourceAcquisitionOrigin};
    use build_consent::source_acquisition::{
        ExternalLocalLineage, ExternalSourceContext, GitCommitId, GitSourceRequest, GitTreeId,
        ImmutableSourceResolution, LocalSourceLimits, SourceContentDigest, SourceLineage,
        SourceRelativePath,
    };

    fn git_resolution(commit_digit: char, tree_digit: char) -> ImmutableSourceResolution {
        ImmutableSourceResolution::git(
            GitCommitId::parse_hex(&commit_digit.to_string().repeat(40)).unwrap(),
            GitTreeId::parse_hex(&tree_digit.to_string().repeat(40)).unwrap(),
        )
        .unwrap()
    }

    fn git_subject(
        name: &str,
        locator: &str,
        resolution: ImmutableSourceResolution,
        dependency_requests: Vec<CanonicalDependencySourceSelection>,
        catalog_dependencies: Vec<CanonicalCatalogDependency>,
    ) -> CanonicalSourceClosureSubject {
        let request = GitSourceRequest::new(locator, Some("main".into())).unwrap();
        let source = ResolvedSourceIdentity::new(
            PackageKey::new(PackageName::parse(name).unwrap(), request.lineage().clone()),
            resolution,
        )
        .unwrap();
        CanonicalSourceClosureSubject {
            target_profile: target::TargetProfile::from_canonical_target_name("linux_x86_64")
                .unwrap(),
            root: CanonicalRootSourceSelection {
                request: CanonicalRootSourceRequest::Git {
                    requested_locator: locator.to_owned(),
                    requested_revision: "main".into(),
                    selection: PackageSelection::Root,
                },
                role: BuildDeclarationKind::Package,
                selected: source.clone(),
            },
            packages: vec![source],
            package_navigations: vec![PackageSourceNavigation::Root],
            package_dependency_projections: vec![
                DependencyProjections::from_executed_requests(std::iter::empty()).unwrap(),
            ],
            dependency_requests,
            catalog_dependencies,
            canonical_bytes: Vec::new(),
            fingerprint: CanonicalSourceClosureSubjectFingerprint([0u8; 32]),
        }
    }

    #[test]
    fn catalog_observer_requires_matching_purpose_and_finds_build_entry_past_product() {
        let root_resolution = git_resolution('1', '2');
        let helper_a = CanonicalDependencySourceRequest::Git {
            explicit_alias: None,
            repository: "https://catalog.invalid/helper-a.git".into(),
            revision: "main".into(),
            selection: PackageSelection::Root,
        };
        let helper_b = CanonicalDependencySourceRequest::Git {
            explicit_alias: None,
            repository: "https://catalog.invalid/helper-b.git".into(),
            revision: "main".into(),
            selection: PackageSelection::Root,
        };
        let root_request =
            GitSourceRequest::new("https://catalog.invalid/workspace.git", Some("main".into()))
                .unwrap();
        let observer_lineage = root_request.lineage().clone();
        let observer_navigation =
            PackageSourceNavigation::Member(SourceRelativePath::parse("unselected").unwrap());
        let observer = CatalogObserver::Member {
            source: ResolvedSourceIdentity::new(
                PackageKey::new(
                    PackageName::parse("unselected").unwrap(),
                    observer_lineage.clone(),
                ),
                root_resolution.clone(),
            )
            .unwrap(),
            navigation: observer_navigation.clone(),
        };
        let provider_a = git_subject(
            "helper_a",
            "https://catalog.invalid/helper-a.git",
            git_resolution('3', '4'),
            Vec::new(),
            Vec::new(),
        );
        let provider_b = git_subject(
            "helper_b",
            "https://catalog.invalid/helper-b.git",
            git_resolution('5', '6'),
            Vec::new(),
            Vec::new(),
        );

        let product_only_entry = CanonicalCatalogDependency {
            preparation: None,
            observer: observer.clone(),
            purpose: DependencyPurpose::Product,
            ordinal: 0,
            request: helper_a.clone(),
            max_reach: Default::default(),
            provider: provider_a.clone(),
        };
        let product_only_subject = git_subject(
            "selected",
            "https://catalog.invalid/workspace.git",
            root_resolution.clone(),
            Vec::new(),
            vec![product_only_entry.clone()],
        );
        let origin = SourceAcquisitionOrigin {
            lineage: &observer_lineage,
            resolution: &root_resolution,
            navigation: &observer_navigation,
            limits: LocalSourceLimits::default(),
        };
        // A Product-only catalog entry must never admit a Build request at the same ordinal.
        let error = admit_locked_issued_source_request(
            &product_only_subject,
            origin,
            DependencyPurpose::Build,
            0,
            &helper_a,
        )
        .unwrap_err();
        assert!(
            error.contains("catalog execution request differs"),
            "unexpected error: {error}"
        );

        // When both Product and Build entries exist at ordinal 0, the Build request must be
        // matched accurately while mismatched requests and non-Build purposes fail closed.
        let build_entry = CanonicalCatalogDependency {
            preparation: None,
            observer,
            purpose: DependencyPurpose::Build,
            ordinal: 0,
            request: helper_b.clone(),
            max_reach: Default::default(),
            provider: provider_b,
        };
        let both_subject = git_subject(
            "selected",
            "https://catalog.invalid/workspace.git",
            root_resolution.clone(),
            Vec::new(),
            vec![product_only_entry, build_entry],
        );
        assert!(
            admit_locked_issued_source_request(
                &both_subject,
                origin,
                DependencyPurpose::Build,
                0,
                &helper_b,
            )
            .is_ok()
        );
        assert!(
            admit_locked_issued_source_request(
                &both_subject,
                origin,
                DependencyPurpose::Build,
                0,
                &helper_a,
            )
            .is_err()
        );
        assert!(
            admit_locked_issued_source_request(
                &both_subject,
                origin,
                DependencyPurpose::Product,
                0,
                &helper_a,
            )
            .is_err()
        );
        let stale_resolution = git_resolution('9', 'a');
        let stale_origin = SourceAcquisitionOrigin {
            resolution: &stale_resolution,
            ..origin
        };
        assert!(
            admit_locked_issued_source_request(
                &both_subject,
                stale_origin,
                DependencyPurpose::Build,
                0,
                &helper_b,
            )
            .is_err()
        );
    }

    #[test]
    fn immutable_git_root_rejects_mutated_resolution_while_external_local_root_allows_it() {
        let locked_git = git_resolution('1', '2');
        let mutated_git = git_resolution('a', 'b');
        let dep_request = DependencySourceRequest::Bundled {
            explicit_alias: None,
            name: PackageName::parse("core").unwrap(),
        };
        let git_root_req =
            GitSourceRequest::new("https://example.invalid/app.git", Some("main".into())).unwrap();
        let git_root_key = PackageKey::new(
            PackageName::parse("app").unwrap(),
            git_root_req.lineage().clone(),
        );
        let git_edge = CanonicalDependencySourceSelection {
            requester: git_root_key.clone(),
            purpose: DependencyPurpose::Product,
            dependency_index: 0,
            request: dep_request.clone(),
            alias: AliasName::parse("core").unwrap(),
            selected: ResolvedSourceIdentity::new(git_root_key.clone(), locked_git.clone())
                .unwrap(),
        };
        let locked_git_subject = git_subject(
            "app",
            "https://example.invalid/app.git",
            locked_git.clone(),
            vec![git_edge],
            Vec::new(),
        );
        assert!(!allows_mutable_root(&locked_git_subject));
        let root_nav = PackageSourceNavigation::Root;
        let same_git_origin = SourceAcquisitionOrigin {
            lineage: git_root_key.source_lineage(),
            resolution: &locked_git,
            navigation: &root_nav,
            limits: LocalSourceLimits::default(),
        };
        assert!(
            admit_locked_issued_source_request(
                &locked_git_subject,
                same_git_origin,
                DependencyPurpose::Product,
                0,
                &dep_request,
            )
            .is_ok()
        );
        let mutated_git_origin = SourceAcquisitionOrigin {
            resolution: &mutated_git,
            ..same_git_origin
        };
        let err = admit_locked_issued_source_request(
            &locked_git_subject,
            mutated_git_origin,
            DependencyPurpose::Product,
            0,
            &dep_request,
        )
        .unwrap_err();
        assert!(
            err.contains("immutable content differs"),
            "unexpected error: {err}"
        );

        // Positive twin: an ExternalLocal root is allowed to differ in content digest during
        // read-only inspection while keeping its exact locked dependency request.
        let local_context = ExternalSourceContext::derive(b"host-a");
        let local_lineage = SourceLineage::ExternalLocal(
            ExternalLocalLineage::from_canonical_path(
                if cfg!(windows) {
                    "C:\\omega-accepted-test"
                } else {
                    "/tmp/omega-accepted-test"
                }
                .to_owned(),
                local_context.clone(),
            )
            .unwrap(),
        );
        let locked_local = ImmutableSourceResolution::ExternalLocal {
            content: SourceContentDigest::derive(b"v1"),
        };
        let mutated_local = ImmutableSourceResolution::ExternalLocal {
            content: SourceContentDigest::derive(b"v2"),
        };
        let local_root_key =
            PackageKey::new(PackageName::parse("app").unwrap(), local_lineage.clone());
        let local_root_identity =
            ResolvedSourceIdentity::new(local_root_key.clone(), locked_local.clone()).unwrap();
        let local_edge = CanonicalDependencySourceSelection {
            requester: local_root_key.clone(),
            purpose: DependencyPurpose::Product,
            dependency_index: 0,
            request: dep_request.clone(),
            alias: AliasName::parse("core").unwrap(),
            selected: local_root_identity.clone(),
        };
        let local_subject = CanonicalSourceClosureSubject {
            target_profile: target::TargetProfile::from_canonical_target_name("linux_x86_64")
                .unwrap(),
            root: CanonicalRootSourceSelection {
                request: CanonicalRootSourceRequest::ExternalLocal {
                    requested_root: b"/tmp/omega-accepted-test".to_vec(),
                    source_context: local_context,
                },
                role: BuildDeclarationKind::Package,
                selected: local_root_identity.clone(),
            },
            packages: vec![local_root_identity],
            package_navigations: vec![PackageSourceNavigation::Root],
            package_dependency_projections: vec![
                DependencyProjections::from_executed_requests(std::iter::empty()).unwrap(),
            ],
            dependency_requests: vec![local_edge],
            catalog_dependencies: Vec::new(),
            canonical_bytes: Vec::new(),
            fingerprint: CanonicalSourceClosureSubjectFingerprint([0u8; 32]),
        };
        assert!(allows_mutable_root(&local_subject));
        let mutated_local_origin = SourceAcquisitionOrigin {
            lineage: local_root_key.source_lineage(),
            resolution: &mutated_local,
            navigation: &root_nav,
            limits: LocalSourceLimits::default(),
        };
        assert!(
            admit_locked_issued_source_request(
                &local_subject,
                mutated_local_origin,
                DependencyPurpose::Product,
                0,
                &dep_request,
            )
            .is_ok()
        );
    }
}
