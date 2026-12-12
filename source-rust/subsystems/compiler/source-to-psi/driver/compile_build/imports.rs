//! Bind each unavailable Build import to the declarations that require it.
use super::PendingBuildImport;
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_text::SourceSpan;

#[derive(Clone, Default)]
pub(in crate::driver) struct DeferredBuildImports {
    by_declaration: Vec<((usize, usize, usize), usize)>,
    imports: Vec<PendingBuildImport>,
}

fn span_key(span: SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

impl DeferredBuildImports {
    pub(super) fn new(imports: Vec<PendingBuildImport>) -> Result<Self, Vec<Diagnostic>> {
        let mut by_declaration = Vec::new();
        let mut errors = Vec::new();
        for (index, import) in imports.iter().enumerate() {
            if import.declarations.is_empty() {
                errors.push(import.refusal());
            }
            for span in &import.declarations {
                by_declaration.push((span_key(SourceSpan::new(import.source, *span)), index));
            }
        }
        if errors.is_empty() {
            if by_declaration.len() > 1 {
                if !by_declaration.is_sorted() {
                    by_declaration.sort_unstable();
                }
                by_declaration.dedup();
            }
            Ok(Self {
                by_declaration,
                imports,
            })
        } else {
            Err(errors)
        }
    }

    pub(in crate::driver) fn require(
        &self,
        declarations: impl Iterator<Item = SourceSpan>,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.imports.is_empty() || self.by_declaration.is_empty() {
            return Ok(());
        }
        let mut missing = Vec::new();
        for span in declarations {
            let key = span_key(span);
            let start = self.by_declaration.partition_point(|(k, _)| *k < key);
            for &(k, index) in &self.by_declaration[start..] {
                if k != key {
                    break;
                }
                missing.push(index);
            }
        }
        if missing.is_empty() {
            Ok(())
        } else {
            if missing.len() > 1 {
                if !missing.is_sorted() {
                    missing.sort_unstable();
                }
                missing.dedup();
            }
            Err(missing
                .into_iter()
                .map(|index| self.imports[index].refusal())
                .collect())
        }
    }
}

impl PendingBuildImport {
    fn refusal(&self) -> Diagnostic {
        let message = if self.target.root.is_none() {
            format!("no admitted logical file `{}`", self.target.path)
        } else {
            format!("Build import `{}` has no supplied source", self.target)
        };
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::MissingBuildImport)
            .with_source_span(SourceSpan::new(self.source, self.span))
    }
}
