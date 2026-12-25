// Source-owned symbol storage, scoped lookup, and toolchain custody gates.
//
// This module is the entry point for the symbol-table subsystem: it re-exports
// the builtin inventories (`builtin`), cross-context declaration retention
// (`retained_declaration`), paged copy-on-write arena storage (`storage`), and
// the `SymbolTable` hierarchy and lookup indices (`table`). Directly in this
// file live the file-level custody gates (`recognize_bundled_core_file`,
// `recognize_build_companion_file`, `core_vocabulary_at`, `core_source_at`,
// `is_build_protocol`) and the name-resolution handle records embedded in
// resolved statements and expressions.
//
// Custody authentication checks origin, package absence/presence,
// package-relative path, and exact source bytes against the compiled-in
// bundled tables so a user file copying a core path and its bytes receives
// neither compiler custody nor core-vocabulary recognition.
//
// Scope boundary: recognizing a bundled core file or vocabulary row here
// grants no execution authority by itself; callers still check declaration
// identity and checked dependency scope.
//
// Provenance: custody unit tests live inline in `mod installed_core_custody`;
// the symbol-table test suite lives in `source_symbols/tests.rs`.

mod builtin;
mod retained_declaration;
mod storage;
mod table;
#[cfg(test)]
mod tests;
pub use builtin::{
    builtin_function_symbols, builtin_type_member_symbols, builtin_type_symbols,
    fixed_core_declaration_symbols, is_builtin_type_spelling,
};
pub use retained_declaration::{SourceSpanCandidates, rejoin_declaration, retain_declaration};
pub use storage::{SymbolHierarchy, SymbolRows};
use symbols::*;
pub use table::{
    ImportedProductMember, JoinedPath, SourceScopedTopLevelBinding, SymbolLookup, SymbolTable,
    SymbolTableAppender, SymbolTableBuilder, SymbolTableExtension, UnresolvedName,
    with_omitted_symbol_table_sources,
};
// Authenticate a single source file against the bundled core library: only a
// file the core supplied, outside any admitted package graph, whose
// package-relative path and complete bytes match one bundled file passes.
pub fn recognize_bundled_core_file(
    file: &source_admission::SourceFile,
) -> Option<language_core::bundled_files::BundledFile> {
    if file.origin != source_admission::SourceOrigin::Toolchain || file.package_identity.is_some() {
        return None;
    }
    let relative = file.path.strip_prefix(&file.package_root).ok()?;
    bundled_declarations::recognize_core_file(relative, file.source.as_bytes())
}

// Authenticate a single source file against the installed Build companions.
// The installed Build library supplies the sandbox streams and launcher
// outside any package graph; the installed system package supplies its
// filesystem file as a package. A user file that copies a companion's path
// and bytes from another supplier is not recognized.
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

// Custody gate in front of the sealed intrinsic catalog: only a file the core
// supplied, outside any admitted package graph, can be classified, and its
// package-relative path, declaration path, and exact source bytes must then
// match one catalog row. A user package that copies a bundled file and its
// names therefore receives no compiler custody.
#[cfg(test)]
pub fn sealed_intrinsic_at(
    file: &source_admission::SourceFile,
    declaration: &str,
) -> Option<language_core::sealed_intrinsics::SealedIntrinsic> {
    language_core::sealed_intrinsics::SealedIntrinsicCatalog::classify_bundled(
        recognize_bundled_core_file(file)?,
        declaration,
    )
}

// Same toolchain gate in front of the core vocabulary catalog. Recognizing a
// core declaration here grants no custody: it only tells checking that the
// declaration is the bundled one its rules are written against.
pub fn core_vocabulary_at(
    file: &source_admission::SourceFile,
    declaration: &str,
) -> Option<language_core::core_vocabulary::CoreVocabulary> {
    language_core::core_vocabulary::CoreVocabularyCatalog::classify_bundled(
        recognize_bundled_core_file(file)?,
        declaration,
    )
}

// Which bundled core source `file` is, behind the same toolchain gate. This
// recognizes the file only; the caller still checks which declaration.
pub fn core_source_at(
    file: &source_admission::SourceFile,
) -> Option<language_core::core_vocabulary::CoreSource> {
    language_core::core_vocabulary::CoreVocabularyCatalog::source_bundled(
        recognize_bundled_core_file(file)?,
    )
}

pub fn is_build_protocol(symbols: &SymbolTable, declaration: SymbolHandle, name: &str) -> bool {
    if !declaration.is_valid() || symbols.name(declaration) != name {
        return false;
    }
    symbols
        .symbol_source_span(declaration)
        .and_then(|span| symbols.source_file(span))
        .is_some_and(|source| {
            source.origin == source_admission::SourceOrigin::Toolchain
                && source.path.as_ref() == std::path::Path::new("<build-prelude>")
        })
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct EvidenceMemberReference<Name> {
    pub term: Name,
    pub member: Name,
    /// The local, formal or constant the term names, or invalid when it
    /// names none. A proof argument reads a constant's or an immutable
    /// local's stored selection through it.
    pub term_symbol: SymbolHandle,
}

#[derive(record_storage::Record)]
pub struct StatementNameResolution<Name: 'static> {
    pub unresolved_name: UnresolvedName,
    pub receiver_symbol: SymbolHandle,
    pub members: arena::HandleSpan<Name>,
    pub head_symbol: SymbolHandle,
    pub symbol: SymbolHandle,
}

impl<Name> std::fmt::Debug for StatementNameResolution<Name> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TableNamePath")
            .field("unresolved_name", &self.unresolved_name)
            .field("receiver_symbol", &self.receiver_symbol)
            .field("members", &self.members)
            .field("head_symbol", &self.head_symbol)
            .field("symbol", &self.symbol)
            .finish()
    }
}

impl<Name> Clone for StatementNameResolution<Name> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Name> Copy for StatementNameResolution<Name> {}

impl<Name> Default for StatementNameResolution<Name> {
    fn default() -> Self {
        Self {
            unresolved_name: UnresolvedName::default(),
            receiver_symbol: SymbolHandle::default(),
            members: arena::HandleSpan::default(),
            head_symbol: SymbolHandle::default(),
            symbol: SymbolHandle::default(),
        }
    }
}

impl<Name> PartialEq for StatementNameResolution<Name> {
    fn eq(&self, other: &Self) -> bool {
        self.unresolved_name == other.unresolved_name
            && self.receiver_symbol == other.receiver_symbol
            && self.members == other.members
            && self.head_symbol == other.head_symbol
            && self.symbol == other.symbol
    }
}

impl<Name> Eq for StatementNameResolution<Name> {}

#[derive(record_storage::Record)]
pub struct ExpressionNameResolution<Name: 'static, StaticArg: 'static> {
    pub members: arena::HandleSpan<Name>,
    pub member_symbols: arena::HandleSpan<SymbolHandle>,
    pub head_symbol: SymbolHandle,
    pub symbol: SymbolHandle,
    pub static_application: arena::Handle<StaticArg>,
    /// The callable whose reserved `result` this name denotes, or invalid
    /// when it denotes no result. Stage 02 sets it once, where it decides a
    /// contract name is the reserved result occurrence
    /// (`wiki/spec/terminal-psi/calls_and_outcomes.md`: "The reserved
    /// result occurrence belongs to its contract owner, not any local or
    /// parameter spelled `result`"), so a later reader takes the result
    /// by this identity instead of comparing the spelling. `symbol` stays
    /// invalid, as before, so readers of the spelling route are unchanged.
    pub reserved_result_of: SymbolHandle,
}

impl<Name, StaticArg> std::fmt::Debug for ExpressionNameResolution<Name, StaticArg> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TableNamePath")
            .field("members", &self.members)
            .field("member_symbols", &self.member_symbols)
            .field("head_symbol", &self.head_symbol)
            .field("symbol", &self.symbol)
            .field("static_application", &self.static_application)
            .field("reserved_result_of", &self.reserved_result_of)
            .finish()
    }
}

impl<Name, StaticArg> Clone for ExpressionNameResolution<Name, StaticArg> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Name, StaticArg> Copy for ExpressionNameResolution<Name, StaticArg> {}

impl<Name, StaticArg> Default for ExpressionNameResolution<Name, StaticArg> {
    fn default() -> Self {
        Self {
            members: arena::HandleSpan::default(),
            member_symbols: arena::HandleSpan::default(),
            head_symbol: SymbolHandle::default(),
            symbol: SymbolHandle::default(),
            static_application: arena::Handle::default(),
            reserved_result_of: SymbolHandle::default(),
        }
    }
}

impl<Name, StaticArg> PartialEq for ExpressionNameResolution<Name, StaticArg> {
    fn eq(&self, other: &Self) -> bool {
        self.members == other.members
            && self.member_symbols == other.member_symbols
            && self.head_symbol == other.head_symbol
            && self.symbol == other.symbol
            && self.static_application == other.static_application
            && self.reserved_result_of == other.reserved_result_of
    }
}

impl<Name, StaticArg> Eq for ExpressionNameResolution<Name, StaticArg> {}

impl<Name, StaticArg> ExpressionNameResolution<Name, StaticArg> {
    pub const fn new(
        members: arena::HandleSpan<Name>,
        member_symbols: arena::HandleSpan<SymbolHandle>,
        head_symbol: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Self {
        Self {
            members,
            member_symbols,
            head_symbol,
            symbol,
            static_application: arena::Handle::invalid(),
            reserved_result_of: SymbolHandle::invalid(),
        }
    }

    pub fn resolved_symbol(&self) -> Option<SymbolHandle> {
        if self.static_application.is_valid() {
            return None;
        }
        self.head_symbol
            .is_valid()
            .then_some(self.head_symbol)
            .or_else(|| self.symbol.is_valid().then_some(self.symbol))
    }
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
        assert!(core_vocabulary_at(&core, name).is_some());
        assert!(core_vocabulary_at(&library, name).is_none());
        assert!(sealed_intrinsic_at(&core, "ProcessExit::exit_process").is_some());
        assert!(sealed_intrinsic_at(&library, "ProcessExit::exit_process").is_none());
    }
}
