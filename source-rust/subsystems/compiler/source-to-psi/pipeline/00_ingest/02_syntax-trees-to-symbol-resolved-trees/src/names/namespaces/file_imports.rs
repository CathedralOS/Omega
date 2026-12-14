//! File-level namespace registration (`use path.omg as alias;`) and machine
//! entry state selection shared between symbol table construction and
//! conformance lookup.

use crate::source_symbols::SymbolTable;
use diagnostics::Diagnostic;

// The named entry takes precedence over the parser's implicit entry. Both the
// symbol table and the provisional conformance catalog use this selection rule.
pub(crate) fn select_machine_entry<T>(
    name: &str,
    mut state_named: impl FnMut(&str) -> Option<T>,
) -> Option<T> {
    // A static call can already carry its fully qualified declaration name
    // when a retained contract is resolved again. Its entry is a child of
    // the selected machine and uses only the final name component.
    let leaf = name.rsplit_once("::").map_or(name, |(_, leaf)| leaf);
    state_named(leaf).or_else(|| state_named("entry"))
}

#[derive(Default)]
pub(crate) struct NamespaceDeclarations {
    file_imports: Vec<FileImport>,
}

/// An authored `use path.omg as alias;`, kept for callers that admit sources
/// without the compiler's file loader.
struct FileImport {
    span: source_text::SourceSpan,
    has_code: bool,
    root: Option<String>,
    path: String,
    alias: String,
}

impl NamespaceDeclarations {
    pub(crate) fn record_import(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        import: &syntax_trees::item::UseItem,
    ) {
        use syntax_trees::item::FileQualifierRole;
        let qualifiers = syntax.items.file_qualifiers(import.qualifiers);
        if !qualifiers
            .iter()
            .any(|usage| usage.role != FileQualifierRole::Product)
        {
            return;
        }
        let mut path = syntax
            .items
            .identifier_path_members(import.components)
            .iter()
            .map(|name| name.as_str(syntax))
            .collect::<Vec<_>>()
            .join("/");
        path.push_str(".omg");
        self.file_imports.push(FileImport {
            span: import.span,
            has_code: qualifiers
                .iter()
                .any(|usage| usage.role == FileQualifierRole::Code),
            root: import
                .root
                .as_ref()
                .map(|name| name.as_str(syntax).to_owned()),
            path,
            alias: import.alias.as_str(syntax).to_owned(),
        });
    }

    /// Register each selected file and its visible aliases before lowering headers.
    pub(crate) fn register(&self, symbols: &mut SymbolTable) -> Result<(), Vec<Diagnostic>> {
        if let Some(sources) = symbols.source_map() {
            let mut registrations = Vec::new();
            for file in sources.selected_files() {
                if file.origin == source_admission::SourceOrigin::Toolchain
                    && file.package_identity.is_none()
                    && !source_admission::source_identity::is_build_prelude_path(&file.path)
                {
                    continue;
                }
                let path = file.directory_namespace().map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidImport),
                    ]
                })?;
                if path.is_empty() || symbols.source_module(file.source_id).is_valid() {
                    continue;
                }
                let anchor = file.source_span(source_text::Span::default());
                registrations.push((
                    file.source_id,
                    path.into_iter()
                        .map(|name| (name.to_owned(), anchor))
                        .collect::<Vec<_>>(),
                ));
            }
            if !registrations.is_empty() {
                symbols
                    .register_source_modules(registrations.iter().map(|(source, members)| {
                        (
                            *source,
                            members.iter().map(|(name, span)| (name.as_str(), *span)),
                        )
                    }))
                    .map_err(|message| {
                        vec![
                            Diagnostic::error(message).with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidImport,
                            ),
                        ]
                    })?;
            }
        }
        for import in &self.file_imports {
            if !import.has_code
                && symbols.source_file(import.span).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Build
                })
            {
                // Only an explicitly supplied host file can be used for ordinary reflection.
                // A similarly named Product file already in the forest is not a host binding.
                continue;
            }
            symbols.register_source_file_import(
                import.span.source_id,
                import.root.as_deref(),
                &import.path,
                &import.alias,
            );
        }
        Ok(())
    }
}
