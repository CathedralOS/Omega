// Mounts frozen Build-generated `.omg` files from the current activation and
// admitted dependency handoffs into `GeneratedFiles` while rejecting collisions
// with authored or previously mounted generated paths.

use diagnostics::Diagnostic;
use std::path::Path;

pub(crate) struct GeneratedFile<'source> {
    pub logical_path: Box<Path>,
    pub source: &'source build_consent::build_output::PackageGeneratedSource,
    pub stratum: source_admission::SourceResolutionStratum,
    pub scope: source_provenance::DependencyScope,
}

impl<'source> GeneratedFile<'source> {
    pub fn source_slab(&self) -> Result<source_admission::SlabStr, Vec<Diagnostic>> {
        self.source
            .slab_bytes()
            .clone()
            .try_into_str()
            .map_err(|_| {
                vec![
                    Diagnostic::error(format!(
                        "included generated source `{}` is not UTF-8 Omega source",
                        self.logical_path.display(),
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })
    }
}

#[derive(Default)]
pub(crate) struct GeneratedFiles<'source> {
    pub entries: Vec<GeneratedFile<'source>>, // Preserves mount order for deterministic admission.
    occupied: Vec<usize>, // Indices into `entries`, sorted by `(logical_path, scope)` for O(log n) collision checks.
}

impl<'source> GeneratedFiles<'source> {
    fn mount(
        &mut self,
        inputs: &crate::PackageCompilationInputs,
        package: semantic_vocabulary::PackageKeyIdentity,
        scope: source_provenance::DependencyScope,
        stratum: source_admission::SourceResolutionStratum,
        sources: &'source [build_consent::build_output::PackageGeneratedSource],
    ) -> Result<(), Vec<Diagnostic>> {
        let root = inputs.package_root(package).ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "internal compiler error: generated files have no configured package root",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        let filesystem = inputs.source_filesystem();
        let generated_root = root.join(source_admission::GENERATED_SOURCE_DIRECTORY);
        for source in sources {
            let filename_str = std::str::from_utf8(source.relative_path()).map_err(|_| {
                vec![
                    Diagnostic::error("generated source path is not valid UTF-8")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
            let filename = Path::new(filename_str);
            let logical_path = generated_root.join(filename);
            let occupied_pos = match self.occupied.last() {
                Some(&last_idx) => {
                    let last = &self.entries[last_idx];
                    match last
                        .logical_path
                        .as_ref()
                        .cmp(logical_path.as_path())
                        .then_with(|| last.scope.cmp(&scope))
                    {
                        std::cmp::Ordering::Less => Err(self.occupied.len()),
                        std::cmp::Ordering::Equal => Ok(self.occupied.len() - 1),
                        std::cmp::Ordering::Greater => {
                            let last_index = self.occupied.len() - 1;
                            search_sorted_by(&self.occupied[..last_index], |&existing| {
                                let entry = &self.entries[existing];
                                entry
                                    .logical_path
                                    .as_ref()
                                    .cmp(logical_path.as_path())
                                    .then_with(|| entry.scope.cmp(&scope))
                            })
                        }
                    }
                }
                None => Err(0),
            };
            if super::files::captured_file(root, filename, filesystem)?.is_some()
                || filesystem.exists(&logical_path)
                || occupied_pos.is_ok()
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "generated logical file `{}` collides with an existing source",
                        filename.display(),
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]);
            }
            let entry_index = self.entries.len();
            self.entries.push(GeneratedFile {
                logical_path: logical_path.into_boxed_path(),
                source,
                scope,
                stratum,
            });
            self.occupied.insert(occupied_pos.unwrap_err(), entry_index);
        }
        Ok(())
    }

    pub fn for_package(
        inputs: &'source crate::PackageCompilationInputs,
        own: &'source [build_consent::build_output::PackageGeneratedSource],
        scope: source_provenance::DependencyScope,
    ) -> Result<Self, Vec<Diagnostic>> {
        use source_admission::SourceResolutionStratum::{
            CurrentActivationExtension, DependencyActivationExtension,
        };
        use source_provenance::DependencyScope::{Build, Product};

        let mut files = Self::default();
        files.mount(
            inputs,
            inputs.root(),
            Product,
            CurrentActivationExtension,
            own,
        )?;
        for (purpose, handoff) in inputs.dependency_build_handoff_instances() {
            let dependency_scope = match purpose {
                crate::build_declarations::DependencyPurpose::Product => Product,
                crate::build_declarations::DependencyPurpose::Build => Build,
            };
            if scope == Product || dependency_scope == Build {
                files.mount(
                    inputs,
                    handoff.package(),
                    dependency_scope,
                    DependencyActivationExtension,
                    handoff.sources(),
                )?;
            }
        }
        Ok(files)
    }

    pub fn for_build_libraries(
        inputs: &'source super::ProductQueryInputs,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut files = Self::default();
        let mut mounted: Vec<semantic_vocabulary::PackageKeyIdentity> = Vec::new();
        for dependency in inputs.build_dependencies() {
            if let Some(handoff) = &dependency.generated
                && !handoff.sources().is_empty()
            {
                let dep_root = dependency.inputs.root();
                let is_new = match mounted.last() {
                    Some(&last) => match last.cmp(&dep_root) {
                        std::cmp::Ordering::Less => {
                            mounted.push(dep_root);
                            true
                        }
                        std::cmp::Ordering::Equal => false,
                        std::cmp::Ordering::Greater => {
                            let last_index = mounted.len() - 1;
                            if let Err(insert_at) =
                                search_sorted_by(&mounted[..last_index], |existing| {
                                    existing.cmp(&dep_root)
                                })
                            {
                                mounted.insert(insert_at, dep_root);
                                true
                            } else {
                                false
                            }
                        }
                    },
                    None => {
                        mounted.push(dep_root);
                        true
                    }
                };
                if is_new {
                    files.mount(
                        &dependency.inputs,
                        dep_root,
                        source_provenance::DependencyScope::Build,
                        source_admission::SourceResolutionStratum::DependencyActivationExtension,
                        handoff.sources(),
                    )?;
                }
            }
        }
        Ok(files)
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

pub(crate) fn generated_file_path(
    package_root: &Path,
    source: &build_consent::build_output::PackageGeneratedSource,
) -> Result<std::path::PathBuf, Vec<Diagnostic>> {
    let filename = std::str::from_utf8(source.relative_path()).map_err(|_| {
        vec![
            Diagnostic::error("generated source path is not valid UTF-8")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })?;
    Ok(package_root
        .join(source_admission::GENERATED_SOURCE_DIRECTORY)
        .join(filename))
}
