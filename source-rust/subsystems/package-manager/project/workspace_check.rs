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

/// One validation subject and the outcome of opening its Product for the requested targets.
pub struct CheckSubject {
    pub entry: PathBuf,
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
    let selected = inputs
        .snapshot
        .as_ref()
        .and_then(|request| match request.capture() {
            BuildSnapshotCapture::Scoped(selected) => Some(selected.clone()),
            _ => None,
        })
        .unwrap_or_else(build_consent::source_acquisition::SourceCaptureRequest::entire_tree);
    let opened = open_products_with(
        ProjectInput::File(root),
        profiles,
        offline,
        timings,
        directory,
        inputs,
        OpenPurpose::Check(write_log),
    )?;
    let (single, workspace) = match opened {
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
            let mut out_of_order_members: Option<
                std::collections::BTreeMap<PathBuf, AcquiredBuildSource>,
            > = None;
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
                if let Some(member_map) = out_of_order_members.as_mut() {
                    if member_map.insert(relative.to_owned(), acquired).is_some() {
                        return Err(describe("duplicate member path".into()));
                    }
                } else if members
                    .last()
                    .is_none_or(|(last, _)| last.as_path() < relative)
                {
                    members.push((relative.to_owned(), acquired));
                } else if members
                    .last()
                    .is_some_and(|(last, _)| last.as_path() == relative)
                {
                    return Err(describe("duplicate member path".into()));
                } else {
                    let mut member_map: std::collections::BTreeMap<_, _> =
                        members.drain(..).collect();
                    if member_map.insert(relative.to_owned(), acquired).is_some() {
                        return Err(describe("duplicate member path".into()));
                    }
                    out_of_order_members = Some(member_map);
                }
            }
            if let Some(member_map) = out_of_order_members {
                members = member_map.into_iter().collect();
            }
            let captured = Arc::new(LocalWorkspaceMembers {
                catalog: catalog.source_capture().clone(),
                members,
            });
            (None, Some((roster.members.clone(), captured)))
        }
    };
    let workspace = workspace.into_iter().flat_map(move |(roster, members)| {
        let mut names: std::collections::BTreeMap<
            package_compilation::build_declarations::ProjectName,
            package_compilation::build_declarations::WorkspaceMemberPath,
        > = std::collections::BTreeMap::new();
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
            .and_then(|opened| match opened {
                OpenedRoot::Product(product, Some(name)) => match names.entry(name) {
                    std::collections::btree_map::Entry::Occupied(existing) => {
                        let previous = existing.get();
                        Err(vec![
                            Diagnostic::error(format!(
                                "duplicate declared name `{}` for workspace members `{}` and `{}`",
                                existing.key().as_str(),
                                previous.as_str(),
                                member.as_str()
                            ))
                            .with_refusal_kind(
                                diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                            ),
                        ])
                    }
                    std::collections::btree_map::Entry::Vacant(slot) => {
                        slot.insert(member.clone());
                        Ok(product)
                    }
                },
                _ => Err(vec![
                    Diagnostic::error(format!(
                        "workspace member `{}` must return a named package or application",
                        member.as_str()
                    ))
                    .with_refusal_kind(
                        diagnostics::PackageRefusalKind::ProjectConfigurationInvalid,
                    ),
                ]),
            });
            CheckSubject { entry, products }
        })
    });
    Ok(single.into_iter().chain(workspace))
}
