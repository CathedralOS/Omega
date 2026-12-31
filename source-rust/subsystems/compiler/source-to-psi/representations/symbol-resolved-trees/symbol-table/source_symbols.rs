// Source-level symbol bindings, builtin function inventory, and bundled-core /
// Build-companion toolchain custody gates consumed by additive side-table
// resolution.
//
// Custody authentication checks origin, package absence/presence,
// package-relative path, and exact source bytes against the compiled-in
// bundled tables so a user file copying a core or companion path and its bytes
// receives no compiler custody.
//
// Scope boundary: recognizing a bundled core or Build-companion file here
// grants no execution authority by itself; callers still check declaration
// identity and checked dependency scope.

mod builtin;

pub use builtin::builtin_function_symbols;

use source_provenance::PackageKeyIdentity;
use source_text::SourceId;
use std::sync::Arc;

// One compiler-owned top-level vocabulary binding for an exact source.
// The authored spelling remains unchanged; only references originating in
// `reference_source` select the same-spelled declaration authored in
// `declaration_source`, while every other source retains ordinary lookup.
#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub struct SourceScopedTopLevelBinding {
    reference_source: SourceId,
    declaration_source: SourceId,
    target: BindingTarget,
    dependency: Option<(Arc<str>, PackageKeyIdentity)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
enum BindingTarget {
    Declaration(Arc<str>),
    PreludeModule(Arc<str>),
    FileAlias(Arc<str>),
    ProductFileAlias(Arc<str>),
}

impl SourceScopedTopLevelBinding {
    pub fn remap_sources(&mut self, remap: impl Fn(SourceId) -> SourceId) {
        self.reference_source = remap(self.reference_source);
        self.declaration_source = remap(self.declaration_source);
    }

    pub fn new(
        reference_source: SourceId,
        declaration_source: SourceId,
        name: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::Declaration(name.into()),
            dependency: None,
        }
    }

    /// Supply an admitted Build protocol namespace to this stage.
    pub fn prelude_module(
        reference_source: SourceId,
        declaration_source: SourceId,
        namespace: &str,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::PreludeModule(Arc::from(namespace)),
            dependency: None,
        }
    }

    /// A file alias selects declarations from exactly one admitted source.
    pub fn file_import(
        reference_source: SourceId,
        declaration_source: SourceId,
        alias: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::FileAlias(alias.into()),
            dependency: None,
        }
    }

    /// Target of a designated product operand in Build code.
    pub fn product_file_import(
        reference_source: SourceId,
        declaration_source: SourceId,
        alias: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::ProductFileAlias(alias.into()),
            dependency: None,
        }
    }

    /// The local file alias can name a different, requester-local package edge.
    /// Only the loader that actually selected that package supplies this evidence.
    pub fn from_dependency(mut self, selected: Option<(&str, PackageKeyIdentity)>) -> Self {
        self.dependency = selected.map(|(alias, package)| (alias.into(), package));
        self
    }

    /// Returns `(package_alias, package_identity)` when this binding crosses a dependency edge.
    pub fn dependency_edge(&self) -> Option<(&str, PackageKeyIdentity)> {
        self.dependency
            .as_ref()
            .map(|(alias, package)| (alias.as_ref(), *package))
    }

    /// The source whose top-level references this binding scopes.
    pub const fn reference_source(&self) -> SourceId {
        self.reference_source
    }

    /// Returns `(alias, target_source)` for file-alias and product-file-alias bindings.
    pub fn file_alias_target(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::FileAlias(alias) | BindingTarget::ProductFileAlias(alias) => {
                Some((alias.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_) | BindingTarget::PreludeModule(_) => None,
        }
    }

    /// Returns `(alias, target_source)` for ordinary file-import aliases (`FileAlias`).
    pub fn file_import_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::FileAlias(alias) => Some((alias.as_ref(), self.declaration_source)),
            BindingTarget::Declaration(_)
            | BindingTarget::PreludeModule(_)
            | BindingTarget::ProductFileAlias(_) => None,
        }
    }

    /// Returns `(alias, target_source)` for designated product-file aliases (`ProductFileAlias`).
    pub fn product_file_import_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::ProductFileAlias(alias) => {
                Some((alias.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_)
            | BindingTarget::PreludeModule(_)
            | BindingTarget::FileAlias(_) => None,
        }
    }

    /// Returns `(namespace, target_source)` for compiler-supplied Build prelude module bindings.
    pub fn prelude_module_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::PreludeModule(namespace) => {
                Some((namespace.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_)
            | BindingTarget::FileAlias(_)
            | BindingTarget::ProductFileAlias(_) => None,
        }
    }

    /// Returns `(dependency_alias, package_key)` when this import crosses a package edge.
    pub fn dependency(&self) -> Option<(&str, PackageKeyIdentity)> {
        self.dependency
            .as_ref()
            .map(|(alias, package)| (alias.as_ref(), *package))
    }
}

/// Authenticate a single source file against the bundled core library: only a
/// file the core supplied, outside any admitted package graph, whose
/// package-relative path and complete bytes match one bundled file passes.
pub fn recognize_bundled_core_file(
    file: &source_admission::SourceFile,
) -> Option<language_core::bundled_files::BundledFile> {
    if file.origin != source_admission::SourceOrigin::Toolchain || file.package_identity.is_some() {
        return None;
    }
    let relative = file.path.strip_prefix(&file.package_root).ok()?;
    bundled_declarations::recognize_core_file(relative, file.source.as_bytes())
}

/// Authenticate a single source file against the installed Build companions.
/// The installed Build library supplies the sandbox streams and launcher
/// outside any package graph; the installed system package supplies its
/// filesystem file as a package. A user file that copies a companion's path
/// and bytes from another supplier is not recognized.
pub fn recognize_build_companion_file(
    file: &source_admission::SourceFile,
) -> Option<language_core::bundled_files::BuildCompanionFile> {
    use language_core::bundled_files::BuildCompanionFile;
    let relative = file.path.strip_prefix(&file.package_root).ok()?;
    let companion =
        BuildCompanionFile::from_package_path(file.package_root.file_name()?, relative)?;
    let supplied = match companion {
        BuildCompanionFile::SandboxStreams
        | BuildCompanionFile::BuildProgram
        | BuildCompanionFile::BuildFilesystem
        | BuildCompanionFile::SandboxDatagram => {
            file.origin == source_admission::SourceOrigin::ToolchainLibrary
                && file.package_identity.is_none()
        }
        BuildCompanionFile::SystemFilesystem => {
            file.origin == source_admission::SourceOrigin::User && file.package_identity.is_some()
        }
    };
    (supplied && bundled_declarations::build_companion_bytes(companion) == file.source.as_bytes())
        .then_some(companion)
}

/// Authenticate a single source file against the installed `{omega}/compiler/`
/// toolchain libraries (`chi.omg`, `psi.omg`, `compiler.omg`).
/// Only a file supplied outside any admitted package graph with
/// `SourceOrigin::ToolchainLibrary`, package root directory `compiler`, and
/// exact compiled-in bytes is recognized; a project-local `compiler/chi.omg`
/// never authenticates as a toolchain compiler library.
pub fn recognize_compiler_library_file(
    file: &source_admission::SourceFile,
) -> Option<language_core::bundled_files::CompilerLibraryFile> {
    use language_core::bundled_files::CompilerLibraryFile;
    if file.origin != source_admission::SourceOrigin::ToolchainLibrary
        || file.package_identity.is_some()
    {
        return None;
    }
    let relative = file.path.strip_prefix(&file.package_root).ok()?;
    let library_file =
        CompilerLibraryFile::from_package_path(file.package_root.file_name()?, relative)?;
    (bundled_declarations::compiler_library_bytes(library_file) == file.source.as_bytes())
        .then_some(library_file)
}

#[cfg(test)]
mod installed_core_custody {
    use super::*;

    #[test]
    fn identical_files_from_the_build_library_do_not_supply_core() {
        use source_admission::{SourceFile, SourceOrigin};
        use std::path::PathBuf;

        let (relative, name, source) =
            bundled_declarations::sealed_intrinsics::hosted_process_exit_sources()[1];
        let occurrence = |root: &str, origin| {
            let root = PathBuf::from(root);
            SourceFile {
                source_id: source_text::SourceId(0),
                path: root.join(relative).into_boxed_path(),
                package_root: root.into_boxed_path(),
                package_identity: None,
                dependency_scope: source_provenance::DependencyScope::Build,
                origin,
                resolution_stratum: Default::default(),
                source: std::str::from_utf8(source).unwrap().into(),
            }
        };
        let core = occurrence("installation/core", SourceOrigin::Toolchain);
        let library = occurrence("installation/build", SourceOrigin::ToolchainLibrary);
        let core_file = recognize_bundled_core_file(&core).expect("bundled core file recognized");
        assert!(recognize_bundled_core_file(&library).is_none());
        assert!(
            language_core::core_vocabulary::CoreVocabularyCatalog::classify_bundled(
                core_file, name
            )
            .is_some()
        );
        assert!(
            language_core::sealed_intrinsics::SealedIntrinsicCatalog::classify_bundled(
                core_file,
                "ProcessExit::exit_process",
            )
            .is_some()
        );
    }

    #[test]
    fn compiler_library_recognition_requires_toolchain_library_origin_and_exact_bytes() {
        use language_core::bundled_files::CompilerLibraryFile;
        use source_admission::{SourceFile, SourceOrigin};
        use std::path::PathBuf;

        for expected in CompilerLibraryFile::ALL {
            let bytes = bundled_declarations::compiler_library_bytes(expected);
            let source_text = std::str::from_utf8(bytes).expect("valid UTF-8 compiler library");
            let make_file = |root: &str, origin: SourceOrigin, package_identity, contents: &str| {
                let root = PathBuf::from(root);
                SourceFile {
                    source_id: source_text::SourceId(0),
                    path: root
                        .join(expected.package_relative_path())
                        .into_boxed_path(),
                    package_root: root.into_boxed_path(),
                    package_identity,
                    dependency_scope: source_provenance::DependencyScope::Product,
                    origin,
                    resolution_stratum: Default::default(),
                    source: contents.into(),
                }
            };
            let authentic = make_file(
                "installation/compiler",
                SourceOrigin::ToolchainLibrary,
                None,
                source_text,
            );
            assert_eq!(recognize_compiler_library_file(&authentic), Some(expected));

            // User-origin copy with identical path and bytes must never authenticate.
            let spoofed_user = make_file("project/compiler", SourceOrigin::User, None, source_text);
            assert_eq!(recognize_compiler_library_file(&spoofed_user), None);

            // Package-owned file must never authenticate.
            let spoofed_pkg = make_file(
                "installation/compiler",
                SourceOrigin::ToolchainLibrary,
                Some(PackageKeyIdentity::from_digest([7u8; 32]).unwrap()),
                source_text,
            );
            assert_eq!(recognize_compiler_library_file(&spoofed_pkg), None);

            // Wrong directory or modified bytes must fail closed.
            let wrong_dir = make_file(
                "installation/build",
                SourceOrigin::ToolchainLibrary,
                None,
                source_text,
            );
            assert_eq!(recognize_compiler_library_file(&wrong_dir), None);

            let altered = format!("{source_text}\n// tampered\n");
            let tampered = make_file(
                "installation/compiler",
                SourceOrigin::ToolchainLibrary,
                None,
                &altered,
            );
            assert_eq!(recognize_compiler_library_file(&tampered), None);
        }
    }
}
