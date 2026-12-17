//! Bind each unavailable Build import to the declarations that require it.
use super::PendingBuildImport;
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_text::SourceSpan;

#[derive(Clone, Default)]
pub(in crate::driver) struct DeferredBuildImports {
    #[cfg(test)]
    by_declaration: Vec<((usize, usize, usize), usize)>,
    #[cfg(test)]
    imports: Vec<PendingBuildImport>,
}

fn span_key(span: SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

impl DeferredBuildImports {
    pub(super) fn new(imports: Vec<PendingBuildImport>) -> Result<Self, Vec<Diagnostic>> {
        let declaration_count: usize = imports.iter().map(|import| import.declarations.len()).sum();
        let mut by_declaration = Vec::with_capacity(declaration_count);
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
                #[cfg(test)]
                by_declaration,
                #[cfg(test)]
                imports,
            })
        } else {
            Err(errors)
        }
    }

    #[cfg(test)]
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

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::{SourceId, Span};

    fn pending_import(source: usize, span: Span, declarations: Vec<Span>) -> PendingBuildImport {
        PendingBuildImport {
            source: SourceId(source),
            span,
            target: crate::SourceImportTarget {
                root: None,
                alias: String::new(),
                path: "missing.omg".to_owned(),
            },
            declarations,
        }
    }

    #[test]
    fn deferred_build_imports_reject_empty_declarations_and_dedup_required_refusals() {
        let empty = DeferredBuildImports::new(vec![pending_import(0, Span::new(0, 5), vec![])]);
        assert!(empty.is_err());

        let deferred = DeferredBuildImports::new(vec![
            pending_import(
                0,
                Span::new(0, 5),
                vec![Span::new(10, 20), Span::new(30, 40)],
            ),
            pending_import(1, Span::new(0, 5), vec![Span::new(50, 60)]),
        ])
        .unwrap();

        // Unrelated declaration passes.
        assert!(
            deferred
                .require([SourceSpan::new(SourceId(0), Span::new(99, 105))].into_iter())
                .is_ok()
        );

        // Two declarations referencing import 0 deduplicate to a single refusal.
        let errors = deferred
            .require(
                [
                    SourceSpan::new(SourceId(0), Span::new(30, 40)),
                    SourceSpan::new(SourceId(0), Span::new(10, 20)),
                ]
                .into_iter(),
            )
            .unwrap_err();
        assert_eq!(errors.len(), 1);
        assert_eq!(
            errors[0].refusal_kind,
            Some(DriverRefusalKind::MissingBuildImport.into())
        );
    }
}
