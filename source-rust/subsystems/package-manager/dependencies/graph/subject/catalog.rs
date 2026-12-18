// Projects and validates flattened catalog execution provider graphs beside `Product` routing.

use super::usage::Budget;
use super::validation::validate_package_navigation;
use super::validation::validate_source_identity;
use super::{
    CanonicalCatalogDependency, CanonicalSourceClosureSubject,
    CanonicalSourceClosureSubjectError as Error, CanonicalSourceClosureSubjectLimits as Limits,
    CatalogObserver,
};
use crate::declarations::dependencies::read::DependencyPurpose;
use crate::declarations::{AliasName, BuildDeclarationKind, PackageKey};
use crate::resolution::graph::{
    ExactTargetPackageSourceClosure, ResolvedPackageSourceClosure, ResolvedSourceIdentity,
};
use crate::resolution::source::{CatalogInput, PackageSourceNavigation};
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use std::iter::once;

impl CanonicalCatalogDependency {
    fn coordinate(&self) -> (&CatalogObserver, Option<usize>, DependencyPurpose, usize) {
        (
            &self.observer,
            self.preparation.as_ref().map(|stage| stage.ordinal),
            self.purpose,
            self.ordinal,
        )
    }
}

fn lookup_catalog_coordinate(
    dependencies: &[CanonicalCatalogDependency],
    coordinate: &(&CatalogObserver, Option<usize>, DependencyPurpose, usize),
) -> Result<usize, usize> {
    let Some(last) = dependencies.last() else {
        return Err(0);
    };
    let last_index = dependencies.len() - 1;
    match last.coordinate().cmp(coordinate) {
        std::cmp::Ordering::Less => return Err(dependencies.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match dependencies[0].coordinate().cmp(coordinate) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match dependencies[1..last_index]
        .binary_search_by(|existing| existing.coordinate().cmp(coordinate))
    {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn contains_sorted_pair<T: Ord>(pairs: &[T], target: &T) -> bool {
    let Some(first) = pairs.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = pairs.len() - 1;
    if last_index == 0 {
        return false;
    }
    match pairs[last_index].cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return false;
    }
    pairs[1..last_index].binary_search(target).is_ok()
}

fn first_membership_index(memberships: &[(&PackageKey, usize)], target: &PackageKey) -> usize {
    let Some((first_key, _)) = memberships.first() else {
        return 0;
    };
    if *first_key >= target {
        return 0;
    }
    let last_index = memberships.len() - 1;
    if memberships[last_index].0 < target {
        return memberships.len();
    }
    if last_index == 1 || memberships[last_index - 1].0 < target {
        return last_index;
    }
    1 + memberships[1..last_index].partition_point(|(key, _)| *key < target)
}

fn record_catalog_inputs<'a>(
    observer: &CatalogObserver,
    inputs: &'a [CatalogInput],
    target_profile: target::TargetProfile,
    limits: Limits,
    dependencies: &mut Vec<CanonicalCatalogDependency>,
    pending: &mut Vec<&'a ResolvedPackageSourceClosure>,
) -> Result<(), Error> {
    for input in inputs {
        let graph = &input.graph;
        let provider = CanonicalSourceClosureSubject::from_resolved_without_catalog(
            &graph.closure.for_exact_target(target_profile),
            limits,
        )?;
        let dependency = CanonicalCatalogDependency {
            observer: observer.clone(),
            preparation: input.preparation.clone(),
            purpose: input.purpose,
            ordinal: input.ordinal,
            request: input.request.source.clone(),
            max_reach: input.request.max_reach.clone(),
            provider,
        };
        let coordinate = dependency.coordinate();
        match lookup_catalog_coordinate(dependencies, &coordinate) {
            Ok(existing_index) => {
                if dependencies[existing_index] != dependency {
                    return Err(Error::new(
                        "catalog observations disagree on executed source custody",
                    ));
                }
            }
            Err(insert_index) => {
                if dependencies.len() >= limits.maximum_dependency_requests {
                    return Err(Error::new("catalog execution exceeds its dependency limit"));
                }
                if insert_index == dependencies.len() {
                    dependencies.push(dependency);
                } else {
                    dependencies.insert(insert_index, dependency);
                }
                pending.push(&graph.closure);
            }
        }
    }
    Ok(())
}

// Walks `pending` closures breadth-first, flattening nested catalog provider graphs into a
// single coordinate-sorted list and rejecting disagreeing custody at the same coordinate.
pub(super) fn project(
    target: &ExactTargetPackageSourceClosure<'_>,
    limits: Limits,
) -> Result<Vec<CanonicalCatalogDependency>, Error> {
    let mut pending = vec![target.source_closure()];
    let mut dependencies: Vec<CanonicalCatalogDependency> = Vec::new();
    let mut position = 0;
    while let Some(closure) = pending.get(position).copied() {
        position += 1;
        for custody in closure.custodies() {
            let evidence = custody.selection_evidence();
            if !evidence.root_inputs().is_empty() {
                let root_observer = CatalogObserver::Workspace {
                    lineage: custody.key().source_lineage().clone(),
                    resolution: custody.resolution().clone(),
                };
                record_catalog_inputs(
                    &root_observer,
                    evidence.root_inputs(),
                    target.target_profile(),
                    limits,
                    &mut dependencies,
                    &mut pending,
                )?;
            }
            for member in evidence.observations() {
                if member.inputs.is_empty() {
                    continue;
                }
                let observer = CatalogObserver::Member {
                    source: ResolvedSourceIdentity::from_validated_parts(
                        member.source.key().clone(),
                        member.source.resolution().clone(),
                    ),
                    navigation: member.source.navigation().clone(),
                };
                record_catalog_inputs(
                    &observer,
                    member.inputs.as_slice(),
                    target.target_profile(),
                    limits,
                    &mut dependencies,
                    &mut pending,
                )?;
            }
        }
    }
    Ok(dependencies)
}

fn collect_anchored_member_pairs<'a>(
    subject: &'a CanonicalSourceClosureSubject,
    dependencies: &'a [CanonicalCatalogDependency],
    budget: &mut Budget,
) -> Result<Vec<(&'a SourceLineage, &'a ImmutableSourceResolution)>, Error> {
    let member_count = once(subject)
        .chain(dependencies.iter().map(|row| &row.provider))
        .map(|graph| {
            graph
                .package_navigations
                .iter()
                .filter(|navigation| matches!(navigation, PackageSourceNavigation::Member(_)))
                .count()
        })
        .sum();
    let mut anchored_member_pairs = budget.reserve(member_count)?;
    for graph in once(subject).chain(dependencies.iter().map(|row| &row.provider)) {
        for (member, navigation) in graph.packages.iter().zip(&graph.package_navigations) {
            if matches!(navigation, PackageSourceNavigation::Member(_)) {
                anchored_member_pairs.push((member.key().source_lineage(), member.resolution()));
            }
        }
    }
    if anchored_member_pairs.len() > 1 {
        if !anchored_member_pairs.is_sorted() {
            anchored_member_pairs.sort_unstable();
        }
        anchored_member_pairs.dedup();
    }
    Ok(anchored_member_pairs)
}

fn has_anchored_member_linear(
    subject: &CanonicalSourceClosureSubject,
    dependencies: &[CanonicalCatalogDependency],
    lineage: &SourceLineage,
    resolution: &ImmutableSourceResolution,
) -> bool {
    once(subject)
        .chain(dependencies.iter().map(|row| &row.provider))
        .any(|graph| {
            graph
                .packages
                .iter()
                .zip(&graph.package_navigations)
                .any(|(member, navigation)| {
                    matches!(navigation, PackageSourceNavigation::Member(_))
                        && member.key().source_lineage() == lineage
                        && member.resolution() == resolution
                })
        })
}

fn collect_package_graph_memberships<'a>(
    subject: &'a CanonicalSourceClosureSubject,
    dependencies: &'a [CanonicalCatalogDependency],
    budget: &mut Budget,
) -> Result<Vec<(&'a PackageKey, usize)>, Error> {
    let total_entries = once(subject)
        .chain(dependencies.iter().map(|row| &row.provider))
        .map(|graph| graph.packages.len())
        .sum();
    let mut memberships = budget.reserve::<(&'a PackageKey, usize)>(total_entries)?;
    for (graph_index, graph) in once(subject)
        .chain(dependencies.iter().map(|row| &row.provider))
        .enumerate()
    {
        for package in &graph.packages {
            memberships.push((package.key(), graph_index));
        }
    }
    if memberships.len() > 1 && !memberships.is_sorted() {
        memberships.sort_unstable();
    }
    Ok(memberships)
}

fn graph_matches_member_ledger(
    graph: &CanonicalSourceClosureSubject,
    member_key: &PackageKey,
    dependency: &CanonicalCatalogDependency,
    expected_alias: &str,
    selected: &ResolvedSourceIdentity,
) -> bool {
    let requests = &graph.dependency_requests;
    let compare = |recorded: &super::CanonicalDependencySourceSelection| {
        recorded
            .requester
            .cmp(member_key)
            .then(recorded.purpose.cmp(&dependency.purpose))
            .then(recorded.dependency_index.cmp(&dependency.ordinal))
    };
    let Some(first) = requests.first() else {
        return false;
    };
    let recorded_index = match compare(first) {
        std::cmp::Ordering::Equal => Some(0),
        std::cmp::Ordering::Greater => None,
        std::cmp::Ordering::Less => {
            let last_index = requests.len() - 1;
            if last_index == 0 {
                None
            } else {
                match compare(&requests[last_index]) {
                    std::cmp::Ordering::Equal => Some(last_index),
                    std::cmp::Ordering::Less => None,
                    std::cmp::Ordering::Greater => {
                        if last_index == 1 {
                            None
                        } else {
                            requests[1..last_index]
                                .binary_search_by(compare)
                                .ok()
                                .map(|offset| offset + 1)
                        }
                    }
                }
            }
        }
    };
    recorded_index
        .map(|index| &requests[index])
        .is_some_and(|recorded| {
            recorded.request == dependency.request
                && recorded.alias.as_str() == expected_alias
                && recorded.selected == *selected
        })
}

// Verifies that every catalog provider is a flat closed package graph at the same target,
// coordinates are strictly ordered, workspace observers anchor to at least one `Member`
// navigation at the same `(lineage, resolution)`, member ledgers agree, and no `PackageKey`
// carries conflicting custody across catalog and `Product` graphs.
pub(super) fn validate(
    subject: &CanonicalSourceClosureSubject,
    dependencies: &[CanonicalCatalogDependency],
    limits: Limits,
    budget: &mut Budget,
) -> Result<(), Error> {
    if dependencies.is_empty() {
        return Ok(());
    }
    let mut packages = subject.packages.len();
    let mut requests = subject.dependency_requests.len();
    let mut previous: Option<&CanonicalCatalogDependency> = None;
    let mut previous_anchored_workspace: Option<(&SourceLineage, &ImmutableSourceResolution)> =
        None;
    let mut anchored_member_pairs: Option<Vec<(&SourceLineage, &ImmutableSourceResolution)>> = None;
    let mut package_graphs: Option<Vec<(&PackageKey, usize)>> = None;
    for dependency in dependencies {
        if !dependency.provider.catalog_dependencies.is_empty()
            || dependency.provider.target_profile != subject.target_profile
            || dependency.provider.root_role() != BuildDeclarationKind::Package
        {
            return Err(Error::new(
                "catalog provider must be a flat closed package source graph at the same target",
            ));
        }
        packages = packages
            .checked_add(dependency.provider.packages.len() + 1)
            .filter(|count| *count <= limits.maximum_packages)
            .ok_or_else(|| Error::new("catalog execution exceeds its package limit"))?;
        requests = requests
            .checked_add(dependency.provider.dependency_requests.len() + 1)
            .filter(|count| *count <= limits.maximum_dependency_requests)
            .ok_or_else(|| Error::new("catalog execution exceeds its dependency limit"))?;
        if let Some(previous) = previous {
            if previous.coordinate() >= dependency.coordinate() {
                return Err(Error::new(
                    "catalog dependencies are not in strict canonical order",
                ));
            }
            if previous.observer == dependency.observer
                && let (Some(left), Some(right)) = (&previous.preparation, &dependency.preparation)
                && left.ordinal == right.ordinal
                && left.successor != right.successor
            {
                return Err(Error::new(
                    "the same catalog Build returned different successor entries",
                ));
            }
        }
        previous = Some(dependency);
        if let Some(member) = dependency.observer.member() {
            validate_source_identity(member, limits.maximum_identity_bytes)?;
            validate_package_navigation(member, dependency.observer.navigation())?;
        } else {
            super::validation::validate_source_lineage(
                dependency.observer.lineage(),
                limits.maximum_identity_bytes,
            )?;
            if !matches!(
                dependency.observer.resolution(),
                ImmutableSourceResolution::Git { .. }
            ) {
                return Err(Error::new(
                    "catalog root has no selected member at its Git resolution",
                ));
            }
            let workspace_key = (
                dependency.observer.lineage(),
                dependency.observer.resolution(),
            );
            if previous_anchored_workspace != Some(workspace_key) {
                let anchored = if let Some(pairs) = anchored_member_pairs.as_deref() {
                    contains_sorted_pair(pairs, &workspace_key)
                } else if previous_anchored_workspace.is_some() {
                    let pairs = collect_anchored_member_pairs(subject, dependencies, budget)?;
                    let found = contains_sorted_pair(&pairs, &workspace_key);
                    anchored_member_pairs = Some(pairs);
                    found
                } else {
                    has_anchored_member_linear(
                        subject,
                        dependencies,
                        workspace_key.0,
                        workspace_key.1,
                    )
                };
                if !anchored {
                    return Err(Error::new(
                        "catalog root has no selected member at its Git resolution",
                    ));
                }
                previous_anchored_workspace = Some(workspace_key);
            }
        }
        super::validation::validate_dependency_request(
            &dependency.request,
            limits.maximum_request_bytes,
        )?;
        let selected = dependency.provider.root().selected();
        if dependency.preparation.is_none()
            && let Some(member) = dependency.observer.member()
        {
            let expected_alias = dependency
                .request
                .explicit_alias()
                .map(AliasName::as_str)
                .unwrap_or_else(|| selected.key().name().as_str());
            if dependencies.len() > 1 {
                let memberships = match package_graphs.as_deref() {
                    Some(memberships) => memberships,
                    None => {
                        let built =
                            collect_package_graph_memberships(subject, dependencies, budget)?;
                        package_graphs.insert(built).as_slice()
                    }
                };
                let start = first_membership_index(memberships, member.key());
                for &(key, graph_index) in &memberships[start..] {
                    if key != member.key() {
                        break;
                    }
                    let graph = if graph_index == 0 {
                        subject
                    } else {
                        &dependencies[graph_index - 1].provider
                    };
                    if !graph_matches_member_ledger(
                        graph,
                        member.key(),
                        dependency,
                        expected_alias,
                        selected,
                    ) {
                        return Err(Error::new(
                            "catalog execution disagrees with the same package's complete dependency ledger",
                        ));
                    }
                }
            } else {
                for graph in once(subject).chain(dependencies.iter().map(|entry| &entry.provider)) {
                    if ResolvedSourceIdentity::index_in(&graph.packages, member.key()).is_some()
                        && !graph_matches_member_ledger(
                            graph,
                            member.key(),
                            dependency,
                            expected_alias,
                            selected,
                        )
                    {
                        return Err(Error::new(
                            "catalog execution disagrees with the same package's complete dependency ledger",
                        ));
                    }
                }
            }
        }
        let navigation = dependency
            .provider
            .package_navigation(selected.key())
            .ok_or_else(|| Error::new("catalog provider root has no navigation"))?;
        super::validation::validate_dependency_selection_kind(
            &dependency.request,
            dependency.observer.lineage(),
            dependency.observer.resolution(),
            selected,
            navigation,
            budget,
        )?;
        let provider = &dependency.provider;
        super::validation::validate_subject(
            &provider.root,
            &provider.packages,
            &provider.package_navigations,
            &provider.package_dependency_projections,
            &provider.dependency_requests,
            limits,
            budget,
        )?;
    }
    let mut sources = budget.reserve(packages)?;
    sources.extend(subject.packages.iter().zip(&subject.package_navigations));
    for dependency in dependencies {
        if let Some(member) = dependency.observer.member() {
            sources.push((member, dependency.observer.navigation()));
        }
        sources.extend(
            dependency
                .provider
                .packages
                .iter()
                .zip(&dependency.provider.package_navigations),
        );
    }
    if sources.len() > 1 && !sources.is_sorted_by(|left, right| left.0.key() <= right.0.key()) {
        sources.sort_unstable_by(|left, right| left.0.key().cmp(right.0.key()));
    }
    if sources
        .windows(2)
        .any(|pair| pair[0].0.key() == pair[1].0.key() && pair[0] != pair[1])
    {
        return Err(Error::new(
            "catalog and Product sources disagree on immutable custody",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        CanonicalDependencySourceRequest, CanonicalRootSourceRequest, CanonicalRootSourceSelection,
    };
    use super::*;
    use crate::declarations::dependencies::read::{DependencyProjections, PackageSelection};
    use crate::declarations::{PackageKey, PackageName};
    use crate::resolution::source::PackageSourceNavigation;
    use build_consent::source_acquisition::{
        GitCommitId, GitSourceRequest, GitTreeId, ImmutableSourceResolution,
    };

    fn source_graph(name: &str, locator: &str) -> CanonicalSourceClosureSubject {
        let request = GitSourceRequest::new(locator, Some("main".into())).unwrap();
        let source = ResolvedSourceIdentity::new(
            PackageKey::new(PackageName::parse(name).unwrap(), request.lineage().clone()),
            ImmutableSourceResolution::git(
                GitCommitId::parse_hex(&"1".repeat(40)).unwrap(),
                GitTreeId::parse_hex(&"2".repeat(40)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        CanonicalSourceClosureSubject::finish(
            target::TargetProfile::from_canonical_target_name("linux_x86_64").unwrap(),
            CanonicalRootSourceSelection {
                request: CanonicalRootSourceRequest::Git {
                    requested_locator: locator.to_owned(),
                    requested_revision: "main".into(),
                    selection: PackageSelection::Root,
                },
                role: BuildDeclarationKind::Package,
                selected: source.clone(),
            },
            vec![source],
            vec![PackageSourceNavigation::Root],
            vec![DependencyProjections::from_executed_requests(std::iter::empty()).unwrap()],
            Vec::new(),
            Limits::default(),
            &mut Budget::new(usize::MAX),
        )
        .unwrap()
    }

    fn catalog_graph() -> CanonicalSourceClosureSubject {
        let root = source_graph("selected", "https://catalog.invalid/workspace.git");
        let provider = source_graph("helper", "https://catalog.invalid/helper.git");
        let dependency = CanonicalCatalogDependency {
            observer: CatalogObserver::Member {
                source: ResolvedSourceIdentity::new(
                    PackageKey::new(
                        PackageName::parse("unselected").unwrap(),
                        root.root.selected.key().source_lineage().clone(),
                    ),
                    root.root.selected.resolution().clone(),
                )
                .unwrap(),
                navigation: PackageSourceNavigation::Member(
                    build_consent::source_acquisition::SourceRelativePath::parse("unselected")
                        .unwrap(),
                ),
            },
            preparation: None,
            purpose: DependencyPurpose::Build,
            ordinal: 0,
            max_reach:
                semantic_vocabulary::dependency_reach::DependencyReach::from_checked_services([
                    "example::Telemetry".to_owned(),
                ]),
            request: CanonicalDependencySourceRequest::Git {
                explicit_alias: None,
                repository: "https://catalog.invalid/helper.git".into(),
                revision: "main".into(),
                selection: PackageSelection::Root,
            },
            provider,
        };
        root.with_catalog_dependencies(
            vec![dependency],
            Limits::default(),
            &mut Budget::new(usize::MAX),
        )
        .unwrap()
    }

    #[test]
    fn catalog_query_roundtrip_keeps_purpose_local_ordinals_distinct() {
        let previous = catalog_graph();
        let mut dependencies = previous.catalog_dependencies.clone();
        let mut queried = dependencies[0].clone();
        queried.purpose = DependencyPurpose::Product;
        dependencies.push(queried);
        dependencies.sort_by_key(|dependency| dependency.purpose);
        let subject = source_graph("selected", "https://catalog.invalid/workspace.git")
            .with_catalog_dependencies(
                dependencies,
                Limits::default(),
                &mut Budget::new(usize::MAX),
            )
            .unwrap();
        let text = subject.canonical_text(Limits::default()).unwrap();
        assert!(text.starts_with("omega-source-closure 8\n"));
        assert!(text.contains("ordinal 0\npurpose \"product\"\n"));
        let recovered =
            CanonicalSourceClosureSubject::recover_text(&text, Limits::default()).unwrap();
        assert_eq!(recovered, subject);
        let mut narrowed = recovered.clone();
        narrowed.catalog_dependencies[0].max_reach = Default::default();
        assert!(!recovered.same_source_graph(&narrowed));
        let narrowed_text = narrowed.canonical_text(Limits::default()).unwrap();
        let narrowed =
            CanonicalSourceClosureSubject::recover_text(&narrowed_text, Limits::default()).unwrap();
        assert_ne!(recovered.fingerprint(), narrowed.fingerprint());
        assert_eq!(recovered.packages().len(), 1);
        assert_eq!(recovered.catalog_dependencies.len(), 2);
        assert!(!previous.same_source_graph(&subject));
        let mut changed = previous.clone();
        changed.catalog_dependencies[0].purpose = DependencyPurpose::Product;
        assert!(
            !previous.same_source_graph(&changed),
            "purpose is a source reuse input"
        );
        assert!(
            CanonicalSourceClosureSubject::recover_text(
                &text.replace("omega-source-closure 8", "omega-source-closure 3"),
                Limits::default()
            )
            .is_err()
        );
    }

    #[test]
    fn catalog_execution_roundtrip_preserves_product_roster_and_helper_pin() {
        let subject = catalog_graph();
        let text = subject.canonical_text(Limits::default()).unwrap();
        assert!(text.starts_with("omega-source-closure 8\n"));
        let recovered =
            CanonicalSourceClosureSubject::recover_text(&text, Limits::default()).unwrap();
        assert_eq!(recovered, subject);
        let mut narrowed = recovered.clone();
        narrowed.catalog_dependencies[0].max_reach = Default::default();
        assert!(!recovered.same_source_graph(&narrowed));
        let narrowed_text = narrowed.canonical_text(Limits::default()).unwrap();
        let narrowed =
            CanonicalSourceClosureSubject::recover_text(&narrowed_text, Limits::default()).unwrap();
        assert_ne!(recovered.fingerprint(), narrowed.fingerprint());
        assert_eq!(
            recovered.packages().len(),
            1,
            "helper is not a Product package"
        );
        let pins = crate::resolution::graph::GitDependencyPins::new(
            &recovered,
            &[],
            build_consent::source_acquisition::git::resolution::GitExactRevisionAcquisition::Offline,
        )
        .unwrap();
        let options = crate::resolution::graph::GitResolutionOptions {
            pins: Some(pins),
            offline: true,
        };
        let request =
            GitSourceRequest::new("https://catalog.invalid/helper.git", Some("main".into()))
                .unwrap();
        let recorded = options.exact_revision(&request).unwrap().unwrap();
        assert_eq!(
            &ImmutableSourceResolution::git(recorded.commit, recorded.tree.unwrap()).unwrap(),
            subject.catalog_dependencies[0]
                .provider
                .root
                .selected
                .resolution()
        );
    }

    #[test]
    fn catalog_execution_refuses_nested_records_duplicates_and_excess_storage() {
        let subject = catalog_graph();
        let text = subject.canonical_text(Limits::default()).unwrap();
        let narrow = Limits {
            maximum_packages: 2,
            ..Limits::default()
        };
        assert!(CanonicalSourceClosureSubject::recover_text(&text, narrow).is_err());
        assert!(
            CanonicalSourceClosureSubject::recover_text_with_usage(&text, Limits::default(), 1)
                .is_err()
        );
        let mut duplicate = subject.catalog_dependencies.clone();
        duplicate.push(duplicate[0].clone());
        let base = source_graph("selected", "https://catalog.invalid/workspace.git");
        assert!(
            base.clone()
                .with_catalog_dependencies(
                    duplicate,
                    Limits::default(),
                    &mut Budget::new(usize::MAX)
                )
                .is_err()
        );
        let mut nested = subject.catalog_dependencies.clone();
        nested[0].provider = subject;
        assert!(
            base.with_catalog_dependencies(nested, Limits::default(), &mut Budget::new(usize::MAX))
                .is_err()
        );
    }

    #[test]
    fn repeated_catalog_stages_keep_their_own_registration_ordinals() {
        let first_graph = catalog_graph();
        let mut first = first_graph.catalog_dependencies[0].clone();
        let successor =
            package_compilation::build_declarations::BuildEntryPath::parse("step.omg".into())
                .unwrap();
        first.preparation = Some(crate::resolution::source::CatalogPreparation {
            ordinal: 0,
            successor: successor.clone(),
        });
        let mut second = first.clone();
        second.preparation = Some(crate::resolution::source::CatalogPreparation {
            ordinal: 1,
            successor,
        });
        let build = |requests| {
            source_graph("selected", "https://catalog.invalid/workspace.git")
                .with_catalog_dependencies(
                    requests,
                    Limits::default(),
                    &mut Budget::new(usize::MAX),
                )
        };
        let subject = build(vec![first.clone(), second.clone()]).unwrap();
        let text = subject.canonical_text(Limits::default()).unwrap();
        assert_eq!(
            CanonicalSourceClosureSubject::recover_text(&text, Limits::default()).unwrap(),
            subject
        );
        assert!(!subject.same_source_graph(&first_graph));
        second.preparation.as_mut().unwrap().ordinal = 0;
        assert!(build(vec![first.clone(), second.clone()]).is_err());
        second.ordinal = 1;
        second.preparation.as_mut().unwrap().successor =
            package_compilation::build_declarations::BuildEntryPath::parse("other.omg".into())
                .unwrap();
        assert!(build(vec![first, second]).is_err());
    }

    #[test]
    fn catalog_free_subject_uses_the_current_identity() {
        let subject = source_graph("selected", "https://catalog.invalid/workspace.git");
        let text = subject.canonical_text(Limits::default()).unwrap();
        assert!(text.starts_with("omega-source-closure 8\n"));
        assert!(text.contains("authored-build 0\n"));
        assert!(text.ends_with("catalog-dependencies 0\nend\n"));
        for retired in 1..8 {
            let old = text.replacen(
                "omega-source-closure 8",
                &format!("omega-source-closure {retired}"),
                1,
            );
            assert!(CanonicalSourceClosureSubject::recover_text(&old, Limits::default()).is_err());
        }
        let version =
            &subject.canonical_bytes()[super::super::SOURCE_CLOSURE_SUBJECT_MAGIC.len()..][..2];
        assert_eq!(
            version,
            super::super::SOURCE_CLOSURE_SUBJECT_ENCODING_VERSION.to_le_bytes()
        );
        assert_eq!(
            CanonicalSourceClosureSubject::recover_text(&text, Limits::default()).unwrap(),
            subject
        );
    }

    #[test]
    fn workspace_observer_anchoring_handles_repeated_and_multiple_workspaces() {
        let resolution = ImmutableSourceResolution::git(
            GitCommitId::parse_hex(&"3".repeat(40)).unwrap(),
            GitTreeId::parse_hex(&"4".repeat(40)).unwrap(),
        )
        .unwrap();
        let member_graph = |name: &str, locator: &str, member_path: &str| {
            let request = GitSourceRequest::new(locator, Some("main".into())).unwrap();
            let source = ResolvedSourceIdentity::new(
                PackageKey::new(PackageName::parse(name).unwrap(), request.lineage().clone()),
                resolution.clone(),
            )
            .unwrap();
            CanonicalSourceClosureSubject::finish(
                target::TargetProfile::from_canonical_target_name("linux_x86_64").unwrap(),
                CanonicalRootSourceSelection {
                    request: CanonicalRootSourceRequest::Git {
                        requested_locator: locator.to_owned(),
                        requested_revision: "main".into(),
                        selection: PackageSelection::Named(PackageName::parse(name).unwrap()),
                    },
                    role: BuildDeclarationKind::Package,
                    selected: source.clone(),
                },
                vec![source],
                vec![PackageSourceNavigation::Member(
                    build_consent::source_acquisition::SourceRelativePath::parse(member_path)
                        .unwrap(),
                )],
                vec![DependencyProjections::from_executed_requests(std::iter::empty()).unwrap()],
                Vec::new(),
                Limits::default(),
                &mut Budget::new(usize::MAX),
            )
            .unwrap()
        };
        let workspace_a_subject =
            member_graph("pkg_a", "https://catalog.invalid/ws_a.git", "pkg_a");
        let workspace_b_provider =
            member_graph("pkg_b", "https://catalog.invalid/ws_b.git", "pkg_b");
        let helper = source_graph("helper", "https://catalog.invalid/helper.git");
        let make_workspace_dep = |lineage,
                                  ordinal,
                                  provider: CanonicalSourceClosureSubject,
                                  repo: &str,
                                  member: Option<&str>| {
            let selection = match member {
                Some(name) => PackageSelection::Named(PackageName::parse(name).unwrap()),
                None => PackageSelection::Root,
            };
            CanonicalCatalogDependency {
                observer: CatalogObserver::Workspace {
                    lineage,
                    resolution: resolution.clone(),
                },
                preparation: None,
                purpose: DependencyPurpose::Build,
                ordinal,
                max_reach: Default::default(),
                request: CanonicalDependencySourceRequest::Git {
                    explicit_alias: None,
                    repository: repo.into(),
                    revision: "main".into(),
                    selection,
                },
                provider,
            }
        };
        let lineage_a = workspace_a_subject
            .root
            .selected
            .key()
            .source_lineage()
            .clone();
        let lineage_b = workspace_b_provider
            .root
            .selected
            .key()
            .source_lineage()
            .clone();
        let mut dependencies = vec![
            make_workspace_dep(
                lineage_a.clone(),
                0,
                workspace_b_provider,
                "https://catalog.invalid/ws_b.git",
                Some("pkg_b"),
            ),
            make_workspace_dep(
                lineage_a,
                1,
                helper.clone(),
                "https://catalog.invalid/helper.git",
                None,
            ),
            make_workspace_dep(
                lineage_b,
                0,
                helper.clone(),
                "https://catalog.invalid/helper.git",
                None,
            ),
        ];
        dependencies.sort_by(|left, right| left.coordinate().cmp(&right.coordinate()));
        let validated = workspace_a_subject
            .clone()
            .with_catalog_dependencies(
                dependencies.clone(),
                Limits::default(),
                &mut Budget::new(usize::MAX),
            )
            .unwrap();
        assert_eq!(validated.catalog_dependencies.len(), 3);

        let unanchored_lineage = GitSourceRequest::new(
            "https://catalog.invalid/ws_unanchored.git",
            Some("main".into()),
        )
        .unwrap()
        .lineage()
        .clone();
        dependencies.push(make_workspace_dep(
            unanchored_lineage,
            0,
            helper,
            "https://catalog.invalid/helper.git",
            None,
        ));
        dependencies.sort_by(|left, right| left.coordinate().cmp(&right.coordinate()));
        assert!(
            workspace_a_subject
                .with_catalog_dependencies(
                    dependencies,
                    Limits::default(),
                    &mut Budget::new(usize::MAX),
                )
                .is_err()
        );
    }
}
