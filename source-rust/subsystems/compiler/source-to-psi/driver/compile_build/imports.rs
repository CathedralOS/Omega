// Maps unavailable Build imports to their requiring declarations so resolution reports missing-import diagnostics only where actually referenced.
use super::PendingBuildImport;
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_text::SourceSpan;

#[derive(Clone, Default)]
pub(in crate::driver) struct DeferredBuildImports {
    by_declaration: Vec<((usize, usize, usize), usize)>, // Sorted, deduped `(source_id, start, end) -> imports index`.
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
                by_declaration,
                imports,
            })
        } else {
            Err(errors)
        }
    }

    fn required_by(&self, declaration: SourceSpan) -> impl Iterator<Item = usize> + '_ {
        let key = span_key(declaration);
        let start = self
            .by_declaration
            .partition_point(|(owner, _)| *owner < key);
        self.by_declaration[start..]
            .iter()
            .take_while(move |(owner, _)| *owner == key)
            .map(|&(_, index)| index)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.imports.is_empty()
    }

    fn declarations_in_range(
        &self,
        source: source_text::SourceId,
        start: usize,
        end: usize,
    ) -> impl Iterator<Item = usize> + '_ {
        let first = self
            .by_declaration
            .partition_point(|&((file, offset, _), _)| (file, offset) < (source.0, start));
        self.by_declaration[first..]
            .iter()
            .take_while(move |&&((file, offset, _), _)| file == source.0 && offset <= end)
            .filter_map(move |&((_, _, last), index)| (last <= end).then_some(index))
    }

    pub(super) fn has_declaration_in_range(
        &self,
        source: source_text::SourceId,
        start: usize,
        end: usize,
    ) -> bool {
        self.declarations_in_range(source, start, end)
            .next()
            .is_some()
    }

    pub(super) fn require_in_ranges(
        &self,
        ranges: &[(source_text::SourceId, usize, usize)],
    ) -> Result<(), Vec<Diagnostic>> {
        if self.imports.is_empty() || self.by_declaration.is_empty() {
            return Ok(());
        }
        let mut missing = Vec::new();
        for &(source, start, end) in ranges {
            missing.extend(self.declarations_in_range(source, start, end));
        }
        if missing.is_empty() {
            Ok(())
        } else {
            missing.sort_unstable();
            missing.dedup();
            Err(missing
                .into_iter()
                .map(|index| self.imports[index].refusal())
                .collect())
        }
    }

    fn collect_missing_sites(
        &self,
        syntax: &syntax_trees::SyntaxTrees,
    ) -> Vec<((usize, usize), usize)> {
        use syntax_trees::item::{FileQualifierRole, Item};

        let mut missing_sites = Vec::new();
        if !self.imports.is_empty() {
            for &handle in syntax.root_item_handles() {
                let Item::Use(import) = syntax.root_item(handle) else {
                    continue;
                };
                let source = import.span.source_id;
                for usage in syntax.items.file_qualifiers(import.qualifiers) {
                    if usage.role != FileQualifierRole::Code {
                        continue;
                    }
                    let owner = SourceSpan::new(source, usage.declaration);
                    if let Some(index) = self.required_by(owner).find(|&index| {
                        let pending = &self.imports[index];
                        pending.span == import.span.span
                            && pending.target.alias.as_ref() == import.alias.as_str(syntax)
                    }) {
                        missing_sites.push(((source.0, usage.offset), index));
                    }
                }
            }
            missing_sites.sort_unstable();
        }
        missing_sites
    }

    pub(super) fn all_refusals_are_deferred(
        &self,
        program: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    ) -> bool {
        use symbol_resolved_trees::side_table::ResolveRefusalKind;

        if self.imports.is_empty() {
            return false;
        }
        let missing_sites = self.collect_missing_sites(&program.ast);
        program.side_table.refusals().iter().all(|refusal| {
            let site = (refusal.span.source_id.0, refusal.span.span.start);
            matches!(
                refusal.kind,
                ResolveRefusalKind::UndeclaredIdentifier | ResolveRefusalKind::UndeclaredType
            ) && missing_sites
                .binary_search_by_key(&site, |&(key, _)| key)
                .is_ok()
        })
    }

    /// Keep unrelated resolution failures, and report each missing host file at its
    /// import only when the refused name begins at an ordinary use of that alias.
    #[cold]
    #[inline(never)]
    pub(super) fn resolution_diagnostics(
        &self,
        program: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    ) -> Vec<Diagnostic> {
        use symbol_resolved_trees::side_table::ResolveRefusalKind;

        let missing_sites = self.collect_missing_sites(&program.ast);

        // Only rewrite undeclared-identifier/type refusals whose start offset
        // matches a code-position qualifier for a pending import, and report
        // each missing import at most once so cascading uses do not spam errors.
        let mut reported = vec![false; self.imports.len()];
        let mut errors = Vec::new();
        for refusal in program.side_table.refusals() {
            let site = (refusal.span.source_id.0, refusal.span.span.start);
            if matches!(
                refusal.kind,
                ResolveRefusalKind::UndeclaredIdentifier | ResolveRefusalKind::UndeclaredType
            ) && let Ok(position) = missing_sites.binary_search_by_key(&site, |&(key, _)| key)
            {
                let index = missing_sites[position].1;
                if !reported[index] {
                    errors.push(self.imports[index].refusal());
                    reported[index] = true;
                }
            } else {
                errors.push(program.resolution_diagnostic(refusal));
            }
        }
        errors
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
            missing.extend(self.required_by(span));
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
    #[cold]
    #[inline(never)]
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
                alias: Box::from(""),
                path: Box::from("missing.omg"),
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
