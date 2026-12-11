//! Advisory uses collected across the staged compilations of one build.
use crate::ParsedStageSources;
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use source_provenance::DependencyScope;
use std::{path::PathBuf, sync::Arc};
use syntax_trees::item::{Item, UseItem};

type ImportIdentity = (PathBuf, usize, Arc<str>);

fn span_key(span: source_text::SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

fn upsert_import(
    entries: &mut Vec<(ImportIdentity, (String, bool))>,
    identity: ImportIdentity,
    alias: impl FnOnce() -> String,
) -> &mut (String, bool) {
    match entries.binary_search_by(|(existing, _)| existing.cmp(&identity)) {
        Ok(index) => &mut entries[index].1,
        Err(index) => {
            entries.insert(index, (identity, (alias(), false)));
            &mut entries[index].1
        }
    }
}

/// The same captured file may be parsed under distinct Build and Product owners.
/// Its path, contents and occurrence identify the authored import across those stages.
#[derive(Clone, Default)]
pub struct FileImportAdvisories(Vec<(ImportIdentity, (String, bool))>);

impl FileImportAdvisories {
    pub fn observe_build(
        &mut self,
        stage: &ParsedStageSources,
        program: &crate::source_state::TypedTrees,
    ) {
        use crate::source_state::machine::MachineBodyStatus;
        let mut deferred: Vec<_> = program
            .machines()
            .iter()
            .filter(|machine| machine.body_status == MachineBodyStatus::Deferred)
            .filter_map(|machine| {
                program
                    .symbols
                    .symbol_provenance_source_span(machine.symbol)
                    .map(span_key)
            })
            .collect();
        deferred.sort_unstable();
        deferred.dedup();
        // A generic declaration counts as used if any of its instantiations was compiled.
        if !deferred.is_empty() {
            let mut complete: Vec<_> = program
                .machines()
                .iter()
                .filter(|machine| machine.body_status == MachineBodyStatus::Complete)
                .filter_map(|machine| {
                    program
                        .symbols
                        .symbol_provenance_source_span(machine.symbol)
                        .map(span_key)
                })
                .collect();
            complete.sort_unstable();
            complete.dedup();
            deferred.retain(|key| complete.binary_search(key).is_err());
        }
        self.observe(stage, DependencyScope::Build, |owner| {
            deferred.binary_search(&span_key(owner)).is_err()
        });
    }

    pub fn observe_product(&mut self, stage: &ParsedStageSources) {
        self.observe(stage, DependencyScope::Product, |_| true);
    }

    fn observe(
        &mut self,
        stage: &ParsedStageSources,
        scope: DependencyScope,
        declaration_used: impl Fn(source_text::SourceSpan) -> bool,
    ) {
        let syntax = &stage.syntax.trees;
        for handle in syntax.root_item_handles() {
            let Item::Use(UseItem {
                span,
                alias,
                qualifiers,
                ..
            }) = syntax.root_item(*handle)
            else {
                continue;
            };
            let Some(file) = stage.files.get(span.source_id) else {
                continue;
            };
            if !stage.files.source_is_selected(span.source_id) || file.dependency_scope != scope {
                continue;
            }
            let identity = (file.path.clone(), span.span.start, Arc::clone(&file.source));
            let seen = qualifiers.iter().any(|usage| {
                declaration_used(source_text::SourceSpan::new(
                    span.source_id,
                    usage.declaration,
                ))
            });
            upsert_import(&mut self.0, identity, || alias.as_str(syntax).to_owned()).1 |= seen;
        }
        for deferred in &stage.syntax.deferred {
            let Some(file) = stage.files.get(deferred.id) else {
                continue;
            };
            if !stage.files.source_is_selected(deferred.id) || file.dependency_scope != scope {
                continue;
            }
            if let Some(summary) = deferred.unit.summary() {
                for import in &summary.imports {
                    let identity = (
                        file.path.clone(),
                        import.span.start,
                        Arc::clone(&file.source),
                    );
                    let seen = import.qualifiers.iter().any(|usage| {
                        declaration_used(source_text::SourceSpan::new(
                            deferred.id,
                            usage.declaration,
                        ))
                    });
                    upsert_import(&mut self.0, identity, || import.target.alias.clone()).1 |= seen;
                }
            } else if let Ok(parsed) = deferred.unit.parsed_unit() {
                let unit_syntax = &parsed.syntax;
                for handle in parsed.root_items() {
                    let Item::Use(UseItem {
                        span,
                        alias,
                        qualifiers,
                        ..
                    }) = unit_syntax.root_item(*handle)
                    else {
                        continue;
                    };
                    let identity = (file.path.clone(), span.span.start, Arc::clone(&file.source));
                    let seen = qualifiers.iter().any(|usage| {
                        declaration_used(source_text::SourceSpan::new(
                            deferred.id,
                            usage.declaration,
                        ))
                    });
                    upsert_import(&mut self.0, identity, || {
                        alias.as_str(unit_syntax).to_owned()
                    })
                    .1 |= seen;
                }
            }
        }
    }

    /// A successfully evaluated Product locator uses the alias in its issuer's file.
    pub fn use_queried_file(&mut self, issuer: &source_admission::SourceFile, name: &str) {
        for ((path, _, source), (alias, used)) in &mut self.0 {
            if path == &issuer.path && alias == name && source == &issuer.source {
                *used = true;
            }
        }
    }

    pub fn extend(&mut self, other: &Self) {
        for (key, (alias, used)) in &other.0 {
            upsert_import(&mut self.0, key.clone(), || alias.clone()).1 |= used;
        }
    }

    pub fn warnings(&self) -> Vec<Diagnostic> {
        self.0
            .iter()
            .filter(|(_, (_, used))| !used)
            .map(|((path, at, source), (alias, _))| {
                let position = source_text::SourcePosition::of(source, *at);
                let mut warning = Diagnostic::warning(format!("unused file import `{alias}`"));
                warning.resolved_location = Some(ResolvedSourceLocation {
                    path: path.clone(),
                    package: None,
                    line: position.line as u32,
                    column: position.column as u32,
                });
                warning
            })
            .collect()
    }
}
