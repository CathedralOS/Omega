// Binds Build-authored Product file aliases against already-admitted Product `SourceFile`s without loading any new files.

use super::core_relative_path;
use build_consent::source_acquisition::capture::SourceFileSystem;
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use source_admission::{SourceFile, SourceResolutionStratum};
use source_compiler::SourceImportTarget;
use source_provenance::DependencyScope;
use source_text::SourceId;
use std::path::{Path, PathBuf};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum FileOwner {
    Package(PackageKeyIdentity),
    Root(Box<Path>),
}

impl FileOwner {
    fn of(source: &SourceFile) -> Self {
        source.package_identity.map_or_else(
            || Self::Root(Box::from(source.package_root.as_path())),
            Self::Package,
        )
    }
}

struct AdmittedFileAlias<'a> {
    source: SourceId,
    span: source_text::Span,
    alias: &'a str,
    package_alias: Option<&'a str>,
    owner: FileOwner,
    filename: &'a str,
}

impl AdmittedFileAlias<'_> {
    fn error(&self, message: String) -> Vec<Diagnostic> {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)
                .with_source_span(source_text::SourceSpan::new(self.source, self.span)),
        ]
    }
}

struct SelectedFiles<'a> {
    root: &'a Path,
    by_filename: Vec<(&'a Path, &'a SourceFile)>, // Sorted by logical relative path; unique per owner.
}

impl<'a> SelectedFiles<'a> {
    fn get(&self, path: &Path) -> Option<&'a SourceFile> {
        lookup_sorted_by(&self.by_filename, |(existing, _)| (*existing).cmp(path))
            .map(|index| self.by_filename[index].1)
    }

    fn resolve(
        &self,
        import: &AdmittedFileAlias<'_>,
        filesystem: &SourceFileSystem,
        core_files: Option<&super::CoreFiles>,
    ) -> Result<Option<SourceId>, Vec<Diagnostic>> {
        let written = Path::new(import.filename);
        let direct = self.get(written);
        // The loader already gave every authored source its captured path.
        if direct.is_some_and(|file| file.resolution_stratum == SourceResolutionStratum::Base)
            // A direct file on the exclusive core mount resolves to exactly
            // the spelling we just looked up. An absent Product selection
            // stays absent even when the file exists in the capture.
            || core_files.is_some_and(|files| files.direct_path(self.root, import.filename).is_some())
            || !filesystem.has_captured_namespace(self.root)
        {
            return Ok(direct.map(|file| file.source_id));
        }
        let Some(path) = super::captured_file(self.root, written, filesystem)? else {
            return Ok(direct.map(|file| file.source_id));
        };
        let target = path
            .strip_prefix(self.root)
            .expect("captured files belong to the selected root");
        if target != written && direct.is_some() {
            return Err(import.error(format!(
                "more than one source was admitted as logical file `{}`",
                import.filename
            )));
        }
        Ok(self.get(target).map(|file| file.source_id))
    }
}

/// A designated Product operand can select a source already admitted in its package.
fn bind_admitted(
    sources: &source_compiler::representations::source_inputs::SourceMap,
    aliases: &[AdmittedFileAlias<'_>],
    filesystem: &SourceFileSystem,
    core_files: Option<&super::CoreFiles>,
) -> Result<
    Vec<source_compiler::representations::source_symbols::SourceScopedTopLevelBinding>,
    Vec<Diagnostic>,
> {
    use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
    if aliases.is_empty() {
        return Ok(Vec::new());
    }
    let mut owners: Vec<&FileOwner> = aliases.iter().map(|entry| &entry.owner).collect();
    owners.sort_unstable();
    owners.dedup();
    let mut selected: Vec<(FileOwner, SelectedFiles<'_>)> = Vec::new();
    for file in sources
        .selected_files()
        .filter(|file| file.dependency_scope == DependencyScope::Product)
    {
        let owner = FileOwner::of(file);
        if lookup_sorted_by(&owners, |existing| (*existing).cmp(&owner)).is_none() {
            continue;
        }
        let logical = sources
            .logical_filename(file.source_id)
            .expect("selected file retains its coordinate")
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason.to_owned())
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        let owner_index = match selected.last() {
            Some((last_owner, _)) if *last_owner == owner => selected.len() - 1,
            Some((last_owner, _)) if *last_owner < owner => {
                selected.push((
                    owner,
                    SelectedFiles {
                        root: &file.package_root,
                        by_filename: Vec::new(),
                    },
                ));
                selected.len() - 1
            }
            None => {
                selected.push((
                    owner,
                    SelectedFiles {
                        root: &file.package_root,
                        by_filename: Vec::new(),
                    },
                ));
                0
            }
            Some(_) => {
                let last_index = selected.len() - 1;
                match search_sorted_by(&selected[..last_index], |(existing, _)| {
                    existing.cmp(&owner)
                }) {
                    Ok(index) => index,
                    Err(index) => {
                        selected.insert(
                            index,
                            (
                                owner,
                                SelectedFiles {
                                    root: &file.package_root,
                                    by_filename: Vec::new(),
                                },
                            ),
                        );
                        index
                    }
                }
            }
        };
        let files = &mut selected[owner_index].1;
        let logical_as_path = Path::new(logical);
        let file_lookup = match files.by_filename.last() {
            Some((last_path, _)) if *last_path < logical_as_path => Err(files.by_filename.len()),
            Some((last_path, _)) if *last_path == logical_as_path => {
                Ok(files.by_filename.len() - 1)
            }
            None => Err(0),
            Some(_) => {
                let last_index = files.by_filename.len() - 1;
                search_sorted_by(&files.by_filename[..last_index], |(existing, _)| {
                    (*existing).cmp(logical_as_path)
                })
            }
        };
        match file_lookup {
            Ok(_) => {
                return Err(vec![
                    Diagnostic::error(format!("multiple sources map to file `{logical}`"))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]);
            }
            Err(insert_at) => files.by_filename.insert(insert_at, (logical_as_path, file)),
        }
    }
    let mut bindings = Vec::new();
    for import in aliases {
        let target = match lookup_sorted_by(&selected, |(owner, _)| owner.cmp(&import.owner)) {
            Some(index) => selected[index].1.resolve(import, filesystem, core_files)?,
            None => None,
        };
        let dependency = match &import.owner {
            FileOwner::Package(package) => import
                .package_alias
                .filter(|alias| *alias != "omega")
                .map(|alias| (alias, *package)),
            FileOwner::Root(_) => None,
        };
        if let Some(target) = target {
            bindings.push(
                SourceScopedTopLevelBinding::product_file_import(
                    import.source,
                    target,
                    import.alias,
                )
                .from_dependency(dependency),
            );
        }
    }
    Ok(bindings)
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

pub(crate) fn build_product_file_imports(
    storage: &crate::source::source_imports::SourceStorage,
    query: Option<&crate::source::source_imports::ProductQueryInputs>,
) -> Result<
    Vec<source_compiler::representations::source_symbols::SourceScopedTopLevelBinding>,
    Vec<Diagnostic>,
> {
    let has_product_files = storage
        .sources
        .selected_files()
        .any(|file| file.dependency_scope == DependencyScope::Product);
    // A computed locator can use a file alias without spelling it as an expression.
    let queried: Vec<_> = query
        .into_iter()
        .flat_map(|inputs| inputs.queried_file_aliases())
        .filter_map(|(author, alias)| Some((storage.sources.rejoined_source_id(author)?, alias)))
        .collect();
    let mut core_root: Option<PathBuf> = None;
    let mut aliases = Vec::new();
    for (_, roots) in storage.source_roots.iter() {
        if roots.build_imports.is_empty() || !storage.sources.source_is_selected(roots.source_id) {
            continue;
        }
        let Some(source) = storage.sources.get(roots.source_id) else {
            continue;
        };
        for import in &roots.build_imports {
            let SourceImportTarget { root, path, alias } = &import.target;
            // A Build import has no corresponding Product alias.
            let used = import.used_in(DependencyScope::Product)
                || queried.contains(&(source.source_id, alias.as_ref()));
            if !used
                || (import.used_in(DependencyScope::Build)
                    && super::is_build_file(root.as_deref(), path))
            {
                continue;
            }
            if !has_product_files {
                // Without admitted Product sources `bind_admitted` cannot emit bindings;
                // preserve only `{omega}` path validation diagnostics.
                if root.as_deref() == Some("omega") {
                    if core_root.is_none() {
                        core_root = Some(match storage.core_files.as_deref() {
                            Some(core) => core.root().to_path_buf(),
                            None => super::super::bundled_core_root()?,
                        });
                    }
                    core_relative_path(path).map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(
                                    diagnostics::BuildRefusalKind::SourceImportInvalid,
                                )
                                .with_source_span(source.source_span(import.span)),
                        ]
                    })?;
                }
                continue;
            }
            let (owner, filename) = match root.as_deref() {
                Some("omega") => {
                    let core = match &core_root {
                        Some(core) => core.clone(),
                        None => {
                            let resolved = match storage.core_files.as_deref() {
                                Some(core) => core.root().to_path_buf(),
                                None => super::super::bundled_core_root()?,
                            };
                            core_root = Some(resolved.clone());
                            resolved
                        }
                    };
                    (
                        FileOwner::Root(core.into_boxed_path()),
                        core_relative_path(path).map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_refusal_kind(
                                        diagnostics::BuildRefusalKind::SourceImportInvalid,
                                    )
                                    .with_source_span(source.source_span(import.span)),
                            ]
                        })?,
                    )
                }
                Some(root) => {
                    let Some(package) = storage
                        .sources
                        .product_dependency_at(source.source_span(import.span), root)
                    else {
                        continue;
                    };
                    (FileOwner::Package(package), path.as_ref())
                }
                None => (
                    storage
                        .sources
                        .product_owner_at(source.source_span(import.span))
                        .map_or_else(
                            || FileOwner::Root(source.package_root.as_path().into()),
                            FileOwner::Package,
                        ),
                    path.as_ref(),
                ),
            };
            aliases.push(AdmittedFileAlias {
                source: roots.source_id,
                span: import.span,
                alias,
                package_alias: root.as_deref(),
                owner,
                filename,
            });
        }
    }
    bind_admitted(
        &storage.sources,
        &aliases,
        &storage.filesystem,
        storage.core_files.as_deref(),
    )
}
