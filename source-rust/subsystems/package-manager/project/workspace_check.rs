// Discovers enclosing Build entries and streams local workspace catalog members as independent check subjects.
//! Select local workspace check subjects from the executing catalog's final declaration.
use super::{OpenPurpose, OpenedRoot, ProjectInput, ProjectProducts, open_products_with};
use crate::resolution::source::{AcquiredBuildSource, LocalWorkspaceMembers};
use build_consent::source_acquisition::{ExternalSourceContext, LocalSourceLimits};
use diagnostics::Diagnostic;
use package_compilation::build_declarations::BuildDeclaration;
use package_compilation::build_execution::BuildSnapshotCapture;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use target::TargetProfile;

/// Find the conventional entry without running ancestor programs to guess their role.
pub fn discover_check_root(directory: &Path) -> Result<PathBuf, String> {
    let mut selected: Option<PathBuf> = None;
    for parent in directory.ancestors() {
        let entry = parent.join("build.omg");
        match std::fs::symlink_metadata(&entry) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
            Err(error) => return Err(format!("cannot inspect {}: {error}", entry.display())),
            Ok(metadata) if !(metadata.is_file() || metadata.is_symlink()) => {
                return Err(format!("{} is not a regular Build entry", entry.display()));
            }
            Ok(_) => {}
        }
        if let Some(nearer) = selected {
            // Refuse ambiguous nested `build.omg` entries rather than running ancestor
            // Builds to guess whether the outer directory is a workspace catalog.
            return Err(format!(
                "multiple enclosing Build entries: {} and {}; name the workspace catalog to check every member, or name the member to check it alone",
                nearer.display(),
                entry.display()
            ));
        }
        selected = Some(entry);
    }
    selected.ok_or_else(|| format!("no enclosing build.omg for {}", directory.display()))
}

/// Package dependency closure for one target without parsing Product `.omg` files.
pub struct GraphProduct {
    pub inputs: package_compilation::PackageCompilationInputs,
    pub dependency_validation: Vec<project_build::build_execution::DependencyValidationSubject>,
}

/// Per-target dependency graph results for one Build root.
pub struct ProjectGraph(pub Vec<(TargetProfile, Result<GraphProduct, Vec<Diagnostic>>)>);

/// One Build root and its resolved package dependency graph across the requested targets.
pub struct GraphSubject {
    pub entry: PathBuf,
    pub targets: Result<ProjectGraph, Vec<Diagnostic>>,
}

/// Evaluate a Build root and resolve its package dependency closures without parsing
/// Product `.omg` source files (used by `omega packages graph`).
pub fn open_graph_subjects<'a>(
    root: &Path,
    profiles: &'a [TargetProfile],
    offline: bool,
    timings: bool,
    directory: &'a Path,
    inputs: super::RootBuildInputs,
    write_log: &'a dyn Fn(&[u8]) -> std::io::Result<()>,
) -> Result<Vec<GraphSubject>, Vec<Diagnostic>> {
    let opened = open_products_with(
        ProjectInput::File(root),
        profiles,
        offline,
        timings,
        directory,
        inputs,
        OpenPurpose::Graph(write_log, None),
    )?;
    match opened {
        OpenedRoot::Graph(graph) => Ok(vec![GraphSubject {
            entry: root.to_path_buf(),
            targets: Ok(graph),
        }]),
        OpenedRoot::Product(products, _) => {
            let mut entries = Vec::with_capacity(profiles.len());
            for &target in profiles {
                let result = products.settle_rechecks(target).and_then(|_| {
                    let product = products.select(target)?;
                    let inputs = product.package_inputs().cloned().ok_or_else(|| {
                        vec![Diagnostic::error("no package inputs").with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        )]
                    })?;
                    Ok(GraphProduct {
                        inputs,
                        dependency_validation: product.evaluated().dependency_validation.clone(),
                    })
                });
                entries.push((target, result));
            }
            Ok(vec![GraphSubject {
                entry: root.to_path_buf(),
                targets: Ok(ProjectGraph(entries)),
            }])
        }
        OpenedRoot::Catalog(_) => Err(vec![
            Diagnostic::error("a workspace catalog has no single package graph")
                .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
        ]),
    }
}

/// One validation subject and the outcome of opening its Product for the requested targets.
pub struct CheckSubject {
    pub entry: PathBuf, // Concrete `build.omg` or entry path for this subject.
    pub products: Result<ProjectProducts, Vec<Diagnostic>>,
}

/// Open one Product at a time. Each member has its own subject, immutable source and
/// deployment decisions. The caller can finish checking it before opening the next one.
/// Each Build emits its captured bytes once when its activation returns.
pub fn open_check_subjects<'a>(
    root: &Path,
    profiles: &'a [TargetProfile],
    offline: bool,
    timings: bool,
    directory: &'a Path,
    inputs: super::RootBuildInputs,
    write_log: &'a dyn Fn(&[u8]) -> std::io::Result<()>,
) -> Result<impl Iterator<Item = CheckSubject> + 'a, Vec<Diagnostic>> {
    check_subjects(
        root,
        profiles,
        (offline, None),
        timings,
        directory,
        inputs,
        write_log,
    )
}

pub(super) fn check_subjects<'a>(
    root: &Path,
    profiles: &'a [TargetProfile],
    mode: (bool, Option<super::check_handoffs::Handoffs>),
    timings: bool,
    directory: &'a Path,
    inputs: super::RootBuildInputs,
    write_log: &'a dyn Fn(&[u8]) -> std::io::Result<()>,
) -> Result<impl Iterator<Item = CheckSubject> + 'a, Vec<Diagnostic>> {
    let (offline, batch) = mode;
    let selected = inputs
        .snapshot
        .as_ref()
        .and_then(|request| {
            if let BuildSnapshotCapture::Scoped(selected) = request.capture() {
                Some(selected.clone())
            } else {
                None
            }
        })
        .unwrap_or_else(build_consent::source_acquisition::SourceCaptureRequest::entire_tree);
    let opened = open_products_with(
        ProjectInput::File(root),
        profiles,
        offline,
        timings,
        directory,
        inputs,
        OpenPurpose::Check(write_log, batch.as_ref()),
    )?;
    if let (Some(batch), OpenedRoot::Product(products, _)) = (batch, &opened) {
        // All requested targets must settle before a later root can reuse
        // any of these handoffs. Keep individual failures on their targets.
        let mut complete = !profiles.is_empty();
        for &target in profiles {
            complete &= products.settle_rechecks(target).is_ok() && products.select(target).is_ok();
        }
        if complete {
            batch.publish();
        }
    }
    let (single, workspace) = match opened {
        OpenedRoot::Graph(_) => {
            return Err(vec![
                Diagnostic::error("graph-only opening cannot serve check subjects")
                    .with_refusal_kind(
                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                    ),
            ]);
        }
        OpenedRoot::Product(products, _) => (
            Some(CheckSubject {
                entry: root.to_owned(),
                products: Ok(products),
            }),
            None,
        ),
        OpenedRoot::Catalog(catalog) => {
            let BuildDeclaration::Workspace(roster) = catalog.declaration() else {
                unreachable!("settlement issued a workspace roster")
            };
            let mut members: Vec<(PathBuf, AcquiredBuildSource)> =
                Vec::with_capacity(roster.members.len());
            for member in &roster.members {
                let relative = Path::new(member.as_str());
                let describe = |reason: String| {
                    vec![
                        Diagnostic::error(format!(
                            "workspace member `{}`: {reason}",
                            member.as_str()
                        ))
                        .with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        ),
                    ]
                };
                let captured = catalog
                    .source_capture()
                    .workspace_member(relative, &selected)
                    .map_err(|error| describe(error.to_string()))?;
                let acquired = AcquiredBuildSource::from_local_capture(
                    captured,
                    LocalSourceLimits::default(),
                    ExternalSourceContext::derive(crate::dependencies::LOCAL_PROJECT_CONTEXT),
                )
                .map_err(|error| describe(error.to_string()))?;
                acquired
                    .require_compilation_source(Path::new("build.omg"))
                    .map_err(|error| describe(error.to_string()))?;
                if members
                    .last()
                    .is_none_or(|(last, _)| last.as_path() < relative)
                {
                    members.push((relative.to_owned(), acquired));
                } else {
                    match super::search_sorted_by(&members, |(existing, _)| {
                        existing.as_path().cmp(relative)
                    }) {
                        Ok(_) => return Err(describe("duplicate member path".into())),
                        Err(insert_index) => {
                            members.insert(insert_index, (relative.to_owned(), acquired));
                        }
                    }
                }
            }
            let captured = Arc::new(LocalWorkspaceMembers {
                catalog: catalog.source_capture().clone(),
                members,
            });
            (None, Some((roster.members.clone(), captured)))
        }
    };
    let workspace = workspace.into_iter().flat_map(move |(roster, members)| {
        let mut names: Vec<(
            package_compilation::build_declarations::ProjectName,
            package_compilation::build_declarations::WorkspaceMemberPath,
        )> = Vec::with_capacity(roster.len());
        roster.into_iter().map(move |member| {
            let acquired = members
                .get(Path::new(member.as_str()))
                .expect("every roster member was captured");
            let entry = acquired.entry_path();
            let products = open_products_with(
                ProjectInput::File(&entry),
                profiles,
                offline,
                timings,
                directory,
                super::RootBuildInputs::default(),
                OpenPurpose::Member(acquired, &members, write_log),
            )
            .and_then(|opened| {
                if let OpenedRoot::Product(product, Some(name)) = opened {
                    if names.last().is_none_or(|(last_name, _)| *last_name < name) {
                        names.push((name, member.clone()));
                        Ok(product)
                    } else {
                        match super::search_sorted_by(&names, |(existing_name, _)| {
                            existing_name.cmp(&name)
                        }) {
                            Ok(existing_index) => {
                                let (existing_name, previous) = &names[existing_index];
                                Err(vec![
                                    Diagnostic::error(format!(
                                        "duplicate declared name `{}` for workspace members `{}` and `{}`",
                                        existing_name.as_str(),
                                        previous.as_str(),
                                        member.as_str()
                                    ))
                                    .with_refusal_kind(
                                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                                    ),
                                ])
                            }
                            Err(insert_index) => {
                                names.insert(insert_index, (name, member.clone()));
                                Ok(product)
                            }
                        }
                    }
                } else {
                    Err(vec![
                        Diagnostic::error(format!(
                            "workspace member `{}` must return a named package or application",
                            member.as_str()
                        ))
                        .with_refusal_kind(
                            diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                        ),
                    ])
                }
            });
            CheckSubject { entry, products }
        })
    });
    Ok(single.into_iter().chain(workspace))
}
