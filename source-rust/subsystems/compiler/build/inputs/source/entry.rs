// Selects Build and Product entry roots and parses named Build profiles from the frozen source capture.

use super::source_imports::SourceStorage;
use diagnostics::Diagnostic;
use source_admission::LoadedSource;
use source_compiler::{CompileTimings, RetainedSourceParse, SourceInput};
use source_provenance::DependencyScope;
use source_text::SourceId;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Clone)]
pub(crate) struct NamedSource {
    pub path: Box<Path>, // Canonical path of the selected entry source file.
    pub syntax: Arc<RetainedSourceParse>, // Parsed syntax retained so profile and `main` discovery do not re-parse.
}

impl record_storage::Record for NamedSource {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.path.to_path_buf().write(output)?;
            self.syntax.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            Ok(Self {
                path: PathBuf::read(input)?.into_boxed_path(),
                syntax: record_storage::Record::read(input)?,
            })
        })
    }
}

impl NamedSource {
    pub fn selected_by(
        &self,
        bindings: &[source_compiler::representations::declaration_selection::ProductEntryBinding],
    ) -> bool {
        use source_compiler::representations::declaration_selection::RootBindingSelection;
        bindings
            .iter()
            .any(|binding| match &binding.implementation {
                RootBindingSelection::Described(description) => {
                    description.declaration.source().path.as_ref() == self.path.as_ref()
                }
                RootBindingSelection::AuthoredPath(name) => {
                    name.as_ref() != "build" && self.syntax.free_machines(name).next().is_some()
                }
            })
    }

    pub fn product_main(
        &self,
        files: &source_compiler::representations::source_inputs::SourceMap,
    ) -> Result<Option<source_admission::RetainedDeclaration>, Vec<Diagnostic>> {
        let Some(file) = files.selected_files().find(|file| {
            file.path.as_ref() == self.path.as_ref()
                && file.dependency_scope == DependencyScope::Product
        }) else {
            return Ok(None);
        };
        let mut candidates = self.syntax.free_machines("main");
        let Some(name) = candidates.next() else {
            return Ok(None);
        };
        if candidates.next().is_some() {
            return Err(vec![
                Diagnostic::error(format!(
                    "multiple free main machines in {}",
                    self.path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        Ok(Some(
            source_admission::RetainedDeclaration::from_source_occurrence(
                file.clone(),
                name,
                symbols::SymbolKind::Machine,
            ),
        ))
    }
}

/// The command operand can name a directory or a Product source. A returned
/// Build entry selects one particular file in the already acquired source.
#[derive(Clone, Copy)]
pub enum CapturedBuildEntry<'source> {
    Initial(&'source Path),
    Profile {
        path: &'source Path,
        name: &'source str,
    },
    Successor {
        path: &'source Path,
        previous_build_files: &'source [std::sync::Arc<Path>],
        /// Identity issued from this capture after its anonymous Build returned.
        source_owner: Option<&'source crate::CompletedAnonymousSource>,
    },
}

impl<'a> CapturedBuildEntry<'a> {
    pub(crate) fn path(self) -> &'a Path {
        match self {
            Self::Initial(path) | Self::Profile { path, .. } | Self::Successor { path, .. } => path,
        }
    }

    pub(crate) fn check_capture(
        self,
        package_inputs: Option<&crate::PackageCompilationInputs>,
        source_capture: Option<&crate::CapturedLocalSource>,
    ) -> Result<(), Vec<Diagnostic>> {
        let Self::Successor {
            path, source_owner, ..
        } = self
        else {
            return Ok(());
        };
        if let Some(owner) = source_owner {
            owner.require_capture(source_capture)?;
        }
        let package_root = source_capture
            .map(|capture| capture.canonical_live_root())
            .or_else(|| {
                let inputs = package_inputs?;
                let root = inputs.package_root(inputs.root())?;
                (inputs.source_filesystem().has_captured_namespace(root)
                    && inputs.package_for_source(path) == Some(inputs.root()))
                .then_some(root)
            })
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "a successor Build entry requires its issuing stage's frozen source",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        let filename = path.strip_prefix(package_root).ok().and_then(Path::to_str);
        if !filename.is_some_and(|name| {
            crate::build_declarations::BuildEntryPath::validate(
                &name.replace(std::path::MAIN_SEPARATOR, "/"),
            )
            .is_ok()
        }) {
            return Err(vec![
                Diagnostic::error(format!(
                    "successor Build entry {} must name a normalized `.omg` file in its source",
                    path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        Ok(())
    }
}

/// Listing reads only the named source and uses the same syntax as selection.
/// It must never run the Build just to find out which profiles exist.
pub fn list_build_profiles(root: &Path) -> Result<Vec<String>, Vec<Diagnostic>> {
    let path = if root.is_dir() {
        let build = root.join("build.omg");
        if build.is_file() {
            build
        } else {
            root.join("main.omg")
        }
    } else {
        root.to_owned()
    };
    let source = std::fs::read_to_string(&path)
        .map_err(|error| profile_error(format!("cannot read {}: {error}", path.display())))?;
    let syntax = parse_entry(&path, source.into(), &mut CompileTimings::default())?;
    let profiles = build_profiles(&syntax, &path)?;
    Ok(profiles
        .into_iter()
        .map(|(name, _)| name.to_owned())
        .collect())
}

fn parse_entry(
    path: &Path,
    source: source_admission::SlabStr,
    timings: &mut CompileTimings,
) -> Result<RetainedSourceParse, Vec<Diagnostic>> {
    let unit = LoadedSource {
        source_id: SourceId(usize::MAX),
        path: Box::from(path),
        source,
        origin: None,
        scope: DependencyScope::Build,
    };
    SourceInput([unit].into_iter().collect())
        .into_parsed_units(timings)?
        .pop()
        .ok_or_else(|| {
            vec![
                Diagnostic::error("parser lost the selected source")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })
}

/// A persisted entry must still name the exact free declaration in the
/// captured file. A prefix in a comment or a nested machine is insufficient.
pub(crate) fn matches_build_entry(path: &Path, source: &str, span: source_text::Span) -> bool {
    let Some(name) = source.get(span.start..span.end) else {
        return false;
    };
    if name == "build" {
        return true;
    }
    let Ok(syntax) = parse_entry(path, source.into(), &mut CompileTimings::default()) else {
        return false;
    };
    build_profiles(&syntax, path).is_ok_and(|profiles| {
        profiles
            .iter()
            .any(|(_, candidate)| *candidate == Some(span))
    })
}

fn profile_error(message: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(message)
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
    ]
}

fn build_profiles<'source>(
    syntax: &'source RetainedSourceParse,
    path: &Path,
) -> Result<Vec<(&'source str, Option<source_text::Span>)>, Vec<Diagnostic>> {
    let mut defaults = syntax.free_machines("build");
    let default = defaults.next();
    if defaults.next().is_some() {
        return Err(profile_error(format!(
            "multiple free build machines in {}",
            path.display()
        )));
    }
    let mut profiles = vec![("default", default)];
    // A standalone Product may have arbitrary helper names.
    if default.is_some() {
        for (name, span) in syntax
            .free_machine_declarations()
            .filter_map(|(machine, span)| {
                source_compiler::BuildStageSource::named_profile(machine, span)
            })
        {
            if name.is_empty() || profiles.iter().any(|(prior, _)| *prior == name) {
                return Err(profile_error(format!(
                    "invalid or duplicate Build profile `{name}` in {}",
                    path.display()
                )));
            }
            profiles.push((name, Some(span)));
        }
    }
    Ok(profiles)
}

/// Source roots for this Build and the Product it can open.
pub(crate) struct StageRoots {
    pub build: Option<(Box<Path>, source_text::Span)>, // Entry path and exact free `build` / profile declaration span, if present.
    pub product: Vec<Box<Path>>, // Product root paths opened alongside or in place of a Build entry.
}

impl StageRoots {
    pub fn prepare(
        entry: CapturedBuildEntry<'_>,
        storage: &mut SourceStorage,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let root = entry.path();
        let successor = matches!(entry, CapturedBuildEntry::Successor { .. });
        let filesystem = &storage.filesystem;
        let path = if !successor && filesystem.is_dir(root) {
            let build = root.join("build.omg");
            if filesystem.is_file(&build) {
                build
            } else {
                root.join("main.omg")
            }
        } else {
            root.to_owned()
        };
        let path = filesystem.canonicalize(&path).map_err(|error| {
            vec![
                Diagnostic::error(format!("cannot select source {}: {error}", path.display()))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        if successor && (!same_file_spelling(&path, root) || !filesystem.is_file(&path)) {
            return Err(vec![
                Diagnostic::error(format!(
                    "successor Build entry {} must select a regular file directly",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        let source = filesystem.read_to_string(&path).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "cannot read selected source {}: {error}",
                    path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        // Assembly adopts this retained parse. Charge the entry here, where
        // it is actually lexed and parsed, alongside the imported files.
        let syntax = parse_entry(&path, source, timings)?;
        let requested = match entry {
            CapturedBuildEntry::Profile { name, .. } => name,
            CapturedBuildEntry::Initial(_) | CapturedBuildEntry::Successor { .. } => "default",
        };
        let profiles = build_profiles(&syntax, &path)?;
        let build_name = profiles
            .iter()
            .find(|(name, _)| *name == requested)
            .map(|(_, span)| *span)
            .ok_or_else(|| {
                let names = profiles
                    .iter()
                    .map(|(name, _)| *name)
                    .collect::<Vec<_>>()
                    .join(", ");
                profile_error(format!(
                    "unknown Build profile `{requested}` in {} (available: {names})",
                    path.display()
                ))
            })?;
        if successor && build_name.is_none() {
            return Err(vec![
                Diagnostic::error(format!(
                    "successor Build entry {} declares no free build machine",
                    path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        let has_main = syntax.free_machines("main").next().is_some();
        let product = if build_name.is_none() || has_main {
            vec![Box::from(path.as_path())]
        } else {
            let main = if successor {
                storage.default_package_root().join("main.omg")
            } else {
                path.with_file_name("main.omg")
            };
            (main != path && filesystem.is_file(&main))
                .then(|| main.into_boxed_path())
                .into_iter()
                .collect()
        };
        let boxed_path = path.into_boxed_path();
        storage.entry = Some(NamedSource {
            path: boxed_path.clone(),
            syntax: Arc::new(syntax),
        });
        Ok(Self {
            build: build_name.map(|name| (boxed_path, name)),
            product,
        })
    }

    pub fn build_entry(
        &self,
        storage: &SourceStorage,
    ) -> Result<Option<source_text::SourceSpan>, Vec<Diagnostic>> {
        self.build
            .as_ref()
            .map(|(path, name)| {
                storage
                    .sources
                    .selected_files()
                    .find(|file| {
                        file.path.as_ref() == path.as_ref()
                            && file.dependency_scope == DependencyScope::Build
                    })
                    .map(|file| file.source_span(*name))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(format!(
                                "selected build source {} is not allowed",
                                path.display()
                            ))
                            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                        ]
                    })
            })
            .transpose()
    }
}

// Comparing Path components would silently discard "." and repeated separators.
// Windows accepts both slash spellings of the same captured logical separator.
fn same_file_spelling(left: &Path, right: &Path) -> bool {
    let portable = |&byte: &u8| {
        if byte == std::path::MAIN_SEPARATOR as u8 {
            b'/'
        } else {
            byte
        }
    };
    let left = left.as_os_str().as_encoded_bytes();
    let right = right.as_os_str().as_encoded_bytes();
    left.iter().map(portable).eq(right.iter().map(portable))
}
#[cfg(test)]
mod tests {
    use super::matches_build_entry;
    use source_text::Span;
    use std::path::Path;

    #[test]
    fn retained_profile_span_must_identify_the_free_declaration() {
        let source = "// build_profile_ci\nmachine build(plan: @mutable BuildPlan) {}\nmachine build_profile_ci(plan: @mutable BuildPlan) {}";
        for (start, name) in source.match_indices("build_profile_ci") {
            let span = Span::new(start, start + name.len());
            assert_eq!(
                matches_build_entry(Path::new("build.omg"), source, span),
                start == source.rfind(name).unwrap()
            );
        }
    }
}
