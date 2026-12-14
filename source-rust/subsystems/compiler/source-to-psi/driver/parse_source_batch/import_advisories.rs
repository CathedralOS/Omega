//! Advisory uses collected across the staged compilations of one build.
use crate::ParsedStageSources;
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use source_provenance::DependencyScope;
use std::cmp::Ordering;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use syntax_trees::item::{Item, UseItem};

type ImportIdentity = (PathBuf, usize, Arc<str>);

fn span_key(span: source_text::SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

fn compare_import_identity(
    existing: &ImportIdentity,
    path: &Path,
    offset: usize,
    source: &str,
) -> Ordering {
    existing
        .0
        .as_path()
        .cmp(path)
        .then_with(|| existing.1.cmp(&offset))
        .then_with(|| existing.2.as_ref().cmp(source))
}

fn upsert_import_ref<'a>(
    entries: &'a mut Vec<(ImportIdentity, (String, bool))>,
    path: &Path,
    offset: usize,
    source: &Arc<str>,
    alias: impl FnOnce() -> String,
) -> &'a mut (String, bool) {
    let index = if let Some((last, _)) = entries.last() {
        match compare_import_identity(last, path, offset, source.as_ref()) {
            Ordering::Less => {
                entries.push((
                    (path.to_path_buf(), offset, Arc::clone(source)),
                    (alias(), false),
                ));
                let last_index = entries.len() - 1;
                return &mut entries[last_index].1;
            }
            Ordering::Equal => {
                let last_index = entries.len() - 1;
                return &mut entries[last_index].1;
            }
            Ordering::Greater => entries[..entries.len() - 1].binary_search_by(|(existing, _)| {
                compare_import_identity(existing, path, offset, source.as_ref())
            }),
        }
    } else {
        Err(0)
    };
    match index {
        Ok(index) => &mut entries[index].1,
        Err(index) => {
            entries.insert(
                index,
                (
                    (path.to_path_buf(), offset, Arc::clone(source)),
                    (alias(), false),
                ),
            );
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
        if deferred.len() > 1 {
            if !deferred.is_sorted() {
                deferred.sort_unstable();
            }
            deferred.dedup();
        }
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
            if complete.len() > 1 {
                if !complete.is_sorted() {
                    complete.sort_unstable();
                }
                complete.dedup();
            }
            if !complete.is_empty() {
                let mut complete_start = 0;
                deferred.retain(|key| {
                    let remaining = &complete[complete_start..];
                    match remaining.binary_search(key) {
                        Ok(offset) => {
                            complete_start += offset + 1;
                            false
                        }
                        Err(offset) => {
                            complete_start += offset;
                            true
                        }
                    }
                });
            }
        }
        self.observe(stage, DependencyScope::Build, |owner| {
            deferred.is_empty() || deferred.binary_search(&span_key(owner)).is_err()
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
        let syntax = stage.syntax.trees.as_ref();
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
            let seen = syntax
                .items
                .file_qualifiers(*qualifiers)
                .iter()
                .any(|usage| {
                    declaration_used(source_text::SourceSpan::new(
                        span.source_id,
                        usage.declaration,
                    ))
                });
            upsert_import_ref(
                &mut self.0,
                &file.path,
                span.span.start,
                &file.source,
                || alias.as_str(syntax).to_owned(),
            )
            .1 |= seen;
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
                    let seen = import.qualifiers.iter().any(|usage| {
                        declaration_used(source_text::SourceSpan::new(
                            deferred.id,
                            usage.declaration,
                        ))
                    });
                    upsert_import_ref(
                        &mut self.0,
                        &file.path,
                        import.span.start,
                        &file.source,
                        || import.target.alias.clone(),
                    )
                    .1 |= seen;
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
                    let seen = unit_syntax
                        .items
                        .file_qualifiers(*qualifiers)
                        .iter()
                        .any(|usage| {
                            declaration_used(source_text::SourceSpan::new(
                                deferred.id,
                                usage.declaration,
                            ))
                        });
                    upsert_import_ref(
                        &mut self.0,
                        &file.path,
                        span.span.start,
                        &file.source,
                        || alias.as_str(unit_syntax).to_owned(),
                    )
                    .1 |= seen;
                }
            }
        }
    }

    /// A successfully evaluated Product locator uses the alias in its issuer's file.
    pub fn use_queried_file(&mut self, issuer: &source_admission::SourceFile, name: &str) {
        let start = self
            .0
            .partition_point(|((path, _, _), _)| path.as_path() < issuer.path.as_path());
        for ((path, _, source), (alias, used)) in &mut self.0[start..] {
            if path != &issuer.path {
                break;
            }
            if alias == name && source == &issuer.source {
                *used = true;
            }
        }
    }

    pub fn extend(&mut self, other: &Self) {
        if other.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            self.0.clone_from(&other.0);
            return;
        }
        let left = std::mem::take(&mut self.0);
        let mut merged = Vec::with_capacity(left.len() + other.0.len());
        let mut left_iter = left.into_iter().peekable();
        let mut right_iter = other.0.iter().peekable();
        while let (Some(left_entry), Some(right_entry)) = (left_iter.peek(), right_iter.peek()) {
            match compare_import_identity(
                &left_entry.0,
                &right_entry.0.0,
                right_entry.0.1,
                right_entry.0.2.as_ref(),
            ) {
                Ordering::Less => merged.push(left_iter.next().expect("peeked")),
                Ordering::Greater => merged.push(right_iter.next().expect("peeked").clone()),
                Ordering::Equal => {
                    let mut combined = left_iter.next().expect("peeked");
                    let right_row = right_iter.next().expect("peeked");
                    combined.1.1 |= right_row.1.1;
                    merged.push(combined);
                }
            }
        }
        merged.extend(left_iter);
        merged.extend(right_iter.cloned());
        self.0 = merged;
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

#[cfg(test)]
mod tests {
    use super::*;
    use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
    use source_text::SourceId;

    #[test]
    fn queried_file_marks_only_matching_path_digest_and_alias_via_partition_point() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let path_c = PathBuf::from("c.omg");
        let src_a: Arc<str> = Arc::from("use x.omg as x;");
        let src_b: Arc<str> = Arc::from("use y.omg as y;\nuse z.omg as z;");
        let src_c: Arc<str> = Arc::from("use w.omg as w;");

        let mut advisories = FileImportAdvisories::default();
        upsert_import_ref(&mut advisories.0, &path_c, 0, &src_c, || "w".to_owned());
        upsert_import_ref(&mut advisories.0, &path_b, 16, &src_b, || "z".to_owned());
        upsert_import_ref(&mut advisories.0, &path_a, 0, &src_a, || "x".to_owned());
        upsert_import_ref(&mut advisories.0, &path_b, 0, &src_b, || "y".to_owned());

        let issuer = SourceFile {
            source_id: SourceId(1),
            path: path_b.clone(),
            package_root: PathBuf::from("."),
            source: Arc::clone(&src_b),
            origin: SourceOrigin::User,
            package_identity: None,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Build,
        };
        advisories.use_queried_file(&issuer, "z");

        assert_eq!(advisories.0.len(), 4);
        assert!(!advisories.0[0].1.1);
        assert!(!advisories.0[1].1.1);
        assert!(advisories.0[2].1.1);
        assert!(!advisories.0[3].1.1);

        let mut stage_two = FileImportAdvisories::default();
        upsert_import_ref(&mut stage_two.0, &path_a, 0, &src_a, || "x".to_owned()).1 |= true;
        advisories.extend(&stage_two);
        assert!(advisories.0[0].1.1);
        assert_eq!(advisories.warnings().len(), 2);
    }
}
