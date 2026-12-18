// We validate a complete `CanonicalSourceClosureSubject` before it can enter a
// package review, lock, or canonical encoding. `validate_subject` checks
// package and edge counts against caller limits and `u32` CSR index bounds,
// validates every package identity, navigation, and authored dependency
// projection (`source`, `dependency`), verifies strict canonical ordering of
// packages and edges, checks root selection (`root`), checks per-edge
// requester/projection/alias/kind consistency, enforces per-requester alias
// uniqueness within each `DependencyPurpose` (skipping scratch allocation when
// a purpose has at most two aliases), and finally runs the iterative CSR DFS
// (`walk::validate`) to prove the graph is one closed, reachable, acyclic DAG.

// Scope boundary: this module checks only the closed structural and identity
// invariants of a subject. It never reads disk, executes `Build`, or checks
// lockfile compiler or policy freshness.

mod dependency;
mod root;
mod source;
mod walk;

pub(super) use dependency::{validate_dependency_request, validate_dependency_selection_kind};
pub(super) use root::canonical_root_request;
pub(super) use source::{validate_package_key, validate_source_lineage};
pub(super) use source::{validate_package_navigation, validate_source_identity};

use super::{
    CanonicalDependencySourceSelection, CanonicalRootSourceSelection,
    CanonicalSourceClosureSubjectError as Error, CanonicalSourceClosureSubjectLimits as Limits,
    usage::Budget,
};
use crate::declarations::dependencies::read::{DependencyProjections, DependencyPurpose};
use crate::resolution::graph::ResolvedSourceIdentity;
use crate::resolution::source::PackageSourceNavigation;
use root::validate_root_request;

pub(super) fn validate_subject(
    root: &CanonicalRootSourceSelection,
    packages: &[ResolvedSourceIdentity],
    navigations: &[PackageSourceNavigation],
    projections: &[DependencyProjections],
    edges: &[CanonicalDependencySourceSelection],
    limits: Limits,
    budget: &mut Budget,
) -> Result<(), Error> {
    if packages.is_empty()
        || packages.len() > limits.maximum_packages
        || packages.len() != navigations.len()
        || packages.len() != projections.len()
    {
        return Err(Error::new(
            "source-closure subject violates its package-count limit",
        ));
    }
    if edges.len() > limits.maximum_dependency_requests {
        return Err(Error::new(
            "source-closure subject violates its request-count limit",
        ));
    }
    if u32::try_from(packages.len()).is_err() || u32::try_from(edges.len()).is_err() {
        return Err(Error::new(
            "source-closure subject does not form one closed reachable acyclic graph",
        ));
    }
    for source in packages {
        validate_source_identity(source, limits.maximum_identity_bytes)?;
    }
    let mut authored = 0usize;
    let mut max_purpose_aliases = 0usize;
    for projection in projections {
        authored = authored
            .checked_add(projection.authored_request_count())
            .filter(|count| *count <= limits.maximum_dependency_requests)
            .ok_or_else(|| {
                Error::new("source-closure dependency projections exceed their request-count limit")
            })?;
        for purpose in DependencyPurpose::ALL {
            let purpose_requests = projection.requests(purpose);
            max_purpose_aliases = max_purpose_aliases.max(purpose_requests.len());
            for request in purpose_requests {
                validate_dependency_request(&request.source, limits.maximum_request_bytes)?;
            }
        }
    }
    if authored != edges.len() {
        return Err(Error::new(
            "source-closure authored and selected dependency counts disagree",
        ));
    }
    if packages
        .windows(2)
        .any(|pair| pair[0].key() >= pair[1].key())
    {
        return Err(Error::new(
            "source-closure packages are not in strict canonical order",
        ));
    }
    let root_index = ResolvedSourceIdentity::exact_index_in(packages, &root.selected)
        .ok_or_else(|| Error::new("root request selection is absent or resolution-mismatched"))?;
    for (source, navigation) in packages.iter().zip(navigations) {
        validate_package_navigation(source, navigation)?;
    }
    validate_root_request(root, &navigations[root_index], limits, budget)?;
    let mut previous: Option<&CanonicalDependencySourceSelection> = None;
    let mut last_requester: Option<usize> = None;
    let mut edge_targets = budget.reserve::<u32>(edges.len())?;
    for edge in edges {
        let requester = match last_requester {
            Some(index) if packages[index].key() == &edge.requester => index,
            _ => {
                let index = ResolvedSourceIdentity::index_in(packages, &edge.requester)
                    .ok_or_else(|| Error::new("dependency request names an unknown requester"))?;
                last_requester = Some(index);
                index
            }
        };
        let projected = projections[requester]
            .requests(edge.purpose)
            .get(edge.dependency_index)
            .ok_or_else(|| {
                Error::new("active dependency selection names an unknown authored occurrence")
            })?;
        if projected.source != edge.request {
            return Err(Error::new(
                "active dependency selection disagrees with its complete projection",
            ));
        }
        let selected = ResolvedSourceIdentity::exact_index_in(packages, &edge.selected)
            .ok_or_else(|| {
                Error::new("dependency request selection is absent or resolution-mismatched")
            })?;
        let alias_matches = match edge.request.explicit_alias() {
            Some(alias) => alias == &edge.alias,
            None => edge.alias.as_str().bytes().eq(edge
                .selected
                .key()
                .name()
                .as_str()
                .bytes()
                .map(|byte| if byte == b'-' { b'_' } else { byte })),
        };
        if !alias_matches {
            return Err(Error::new(
                "dependency request alias disagrees with its authored selection",
            ));
        }
        if previous.is_some_and(|previous| {
            (
                &previous.requester,
                previous.purpose,
                previous.dependency_index,
            ) >= (&edge.requester, edge.purpose, edge.dependency_index)
        }) {
            return Err(Error::new(
                "dependency requests are not in strict canonical order",
            ));
        }
        validate_dependency_selection_kind(
            &edge.request,
            packages[requester].key().source_lineage(),
            packages[requester].resolution(),
            &edge.selected,
            &navigations[selected],
            budget,
        )?;
        edge_targets.push(selected as u32);
        previous = Some(edge);
    }
    if edges.is_empty() {
        return walk::validate(packages.len(), &[], &edge_targets, root_index, budget);
    }
    let mut edge_ranges = budget.reserve::<(u32, u32)>(packages.len())?;
    let mut aliases = if max_purpose_aliases > 2 {
        budget.reserve::<&str>(max_purpose_aliases)?
    } else {
        Vec::new()
    };
    let mut edge_cursor = 0usize;
    for (source, projection) in packages.iter().zip(projections) {
        let start = edge_cursor;
        while edge_cursor < edges.len() && &edges[edge_cursor].requester == source.key() {
            edge_cursor += 1;
        }
        edge_ranges.push((start as u32, edge_cursor as u32));
        let selected = &edges[start..edge_cursor];
        let mut purpose_cursor = 0usize;
        for purpose in DependencyPurpose::ALL {
            let authored_requests = projection.requests(purpose);
            let purpose_start = purpose_cursor;
            let mut expected_index = 0usize;
            while purpose_cursor < selected.len() && selected[purpose_cursor].purpose == purpose {
                if selected[purpose_cursor].dependency_index != expected_index {
                    return Err(Error::new(
                        "dependency selections do not match the authored dependency list",
                    ));
                }
                expected_index += 1;
                purpose_cursor += 1;
            }
            if expected_index != authored_requests.len() {
                return Err(Error::new(
                    "dependency selections do not match the authored dependency list",
                ));
            }
            let purpose_edges = &selected[purpose_start..purpose_cursor];
            match purpose_edges {
                [] | [_] => {}
                [first, second] => {
                    if first.alias == second.alias {
                        return Err(Error::new(
                            "dependency aliases are not unique within their requester and purpose",
                        ));
                    }
                }
                many => {
                    aliases.clear();
                    aliases.extend(many.iter().map(|edge| edge.alias.as_str()));
                    aliases.sort_unstable();
                    if aliases.windows(2).any(|pair| pair[0] == pair[1]) {
                        return Err(Error::new(
                            "dependency aliases are not unique within their requester and purpose",
                        ));
                    }
                }
            }
        }
        if purpose_cursor != selected.len() {
            return Err(Error::new(
                "dependency selections do not match the authored dependency list",
            ));
        }
    }
    walk::validate(
        packages.len(),
        &edge_ranges,
        &edge_targets,
        root_index,
        budget,
    )
}
