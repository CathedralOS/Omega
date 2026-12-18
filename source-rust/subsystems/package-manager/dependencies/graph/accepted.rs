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
        std::ptr::eq(graph, subject),
    )?;
    Ok(())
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
        let dependency = subject
            .catalog_dependencies()
            .iter()
            .find(|dependency| {
                dependency.observer.lineage() == origin.lineage
                    && dependency.observer.navigation() == origin.navigation
                    && dependency.ordinal == ordinal
            })
            .ok_or("requesting source is absent from locked graph")?;
        if purpose != DependencyPurpose::Build
            || dependency.observer.resolution() != origin.resolution
            || &dependency.request != request
        {
            return Err(
                "catalog execution request differs from its locked source occurrence".into(),
            );
        }
        return Ok(());
    };
    if matching.any(|(_, _, package)| package != expected) {
        return Err("locked graph has multiple package owners for requesting source".into());
    }
    if expected.key() != subject.root().selected().key()
        && expected.resolution() != origin.resolution
    {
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
