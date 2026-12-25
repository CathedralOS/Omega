// Resolves declaration-path and file-qualifier queries recorded on
// `ProductQueryInputs` back to their authoring source's Product imports or
// successor entry.

use super::{ProductQueryInputs, SourceStorage};
use diagnostics::Diagnostic;
use source_admission::SourceFile;
use source_text::{SourceSpan, Span};
use std::path::PathBuf;

#[derive(Clone, Debug)]
pub(super) struct DeclarationLookup {
    author: SourceFile,
    span: Span,
    alias: Option<Box<str>>, // `Some` for a file-qualified operand; `None` resolves against the successor entry.
}

impl PartialEq for DeclarationLookup {
    fn eq(&self, other: &Self) -> bool {
        // `span` only constructs the author's `SourceSpan`; file resolution and
        // package ownership depend solely on the authoring `SourceFile` and alias.
        self.author == other.author && self.alias == other.alias
    }
}

impl Eq for DeclarationLookup {}

impl ProductQueryInputs {
    pub fn with_declaration_path(mut self, author: &SourceFile, span: Span, path: &[u8]) -> Self {
        // A file-qualified operand can be resolved entirely from its actual import.
        // An unqualified operand can also name a declaration in the successor entry.
        if let Ok(name) = std::str::from_utf8(path) {
            let alias = semantic_vocabulary::SourceLocator::parse(name)
                .and_then(|operand| operand.alias)
                .map(Box::<str>::from);
            self.declarations.push(DeclarationLookup {
                author: author.clone(),
                span,
                alias,
            });
        }
        self
    }

    /// A nested static argument selects a file even when the outer member is
    /// named by package. Mount it under the argument author's Product scope.
    pub fn with_file_qualifier(mut self, author: &SourceFile, span: Span, alias: &str) -> Self {
        let lookup = DeclarationLookup {
            author: author.clone(),
            span,
            alias: Some(Box::from(alias)),
        };
        if !self.declarations.contains(&lookup) {
            self.declarations.push(lookup);
        }
        self
    }

    /// File aliases that an executed Product query selected, in its issuing source.
    pub fn queried_file_aliases(&self) -> impl Iterator<Item = (&SourceFile, &str)> {
        self.declarations.iter().filter_map(|lookup| {
            let alias = lookup.alias.as_deref()?;
            Some((&lookup.author, alias))
        })
    }

    pub(crate) fn declaration_sources(
        &self,
        storage: &mut SourceStorage,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let mut paths = Vec::new();
        for lookup in &self.declarations {
            paths.extend(lookup.sources(self, storage)?);
        }
        if paths.len() > 1 && !paths.windows(2).all(|pair| pair[0] < pair[1]) {
            if !paths.is_sorted() {
                paths.sort();
            }
            paths.dedup();
        }
        Ok(paths)
    }

    pub fn with_successor_entry(
        mut self,
        entry: crate::build_declarations::BuildEntryPath,
    ) -> Self {
        self.successor = Some(entry);
        self
    }

    pub(crate) fn successor_entry(&self) -> Option<&crate::build_declarations::BuildEntryPath> {
        self.successor.as_ref()
    }

    pub fn without_declarations(&self) -> Self {
        let mut base = self.clone();
        base.declarations.clear();
        base
    }
}

impl DeclarationLookup {
    fn sources(
        &self,
        inputs: &ProductQueryInputs,
        storage: &mut SourceStorage,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let author = storage
            .sources
            .rejoined_source_id(&self.author)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "Product query author lost its admitted source correspondence",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        if let Some(alias) = &self.alias {
            return super::super::files::product_file_sources(
                storage,
                SourceSpan::new(author, self.span),
                alias,
                inputs.graphs().chain(inputs.named_source.iter()),
            );
        }
        Ok(inputs
            .successor_entry()
            .map(|entry| storage.default_package_root().join(entry.as_str()))
            .into_iter()
            .collect())
    }
}
