// Tracks unused file-import advisories merged across Build and Product compilation stages.

use crate::ParsedStageSources;
#[cfg(test)]
use crate::driver::advisories::upsert_sorted_ref;
use crate::driver::advisories::{AdvisoryKey, merge_sorted_advisories};
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use source_provenance::DependencyScope;
use std::path::Path;
use std::sync::Arc;
use syntax_trees::item::{Item, UseItem};

#[derive(Clone, Default)]
struct ImportUsage {
    alias: Arc<str>,
    used: bool,
}

fn span_key(span: source_text::SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

/// The same captured file may be parsed under distinct Build and Product owners.
/// Its path, contents and occurrence identify the authored import across those stages.
#[derive(Clone, Default)]
pub struct FileImportAdvisories(
    Vec<(AdvisoryKey, ImportUsage)>, // Sorted by `AdvisoryKey`; `used` is OR-merged across Build and Product stages.
);

impl FileImportAdvisories {
    #[cfg(test)]
    fn upsert_import_ref(
        &mut self,
        path: &std::path::Path,
        offset: usize,
        source: &source_files::SlabStr,
        alias: &str,
        used: bool,
    ) {
        let usage = upsert_sorted_ref(&mut self.0, path, offset, source, || ImportUsage {
            alias: Arc::from(alias),
            used: false,
        });
        usage.used |= used;
    }

    pub fn observe_product(&mut self, stage: &ParsedStageSources) {
        self.observe(stage, DependencyScope::Product, |_| true);
    }

    pub fn observe_build_syntax(&mut self, stage: &ParsedStageSources) {
        self.observe(stage, DependencyScope::Build, |_| true);
    }

    /// Observe Build import usage directly from frozen `SyntaxTrees` +
    /// [`prepared_source::side_table::PreparedSideTable`] without touching
    /// legacy `TypedTrees`.
    pub fn observe_build_from_side_tables(
        &mut self,
        stage: &ParsedStageSources,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        prepared: &prepared_source::side_table::PreparedSideTable,
    ) {
        let mut prepared_decl_indices: Vec<u32> = prepared
            .specs
            .iter()
            .map(|spec| spec.declaration_index)
            .collect();
        prepared_decl_indices.sort_unstable();
        prepared_decl_indices.dedup();

        let syntax = stage.syntax.trees.as_ref();
        let mut unreferenced: Vec<_> = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Machine(machine) = syntax.root_item(handle) else {
                    return None;
                };
                let slot = dense_index.items.slot_index(handle)?;
                prepared_decl_indices
                    .binary_search(&slot)
                    .is_err()
                    .then(|| span_key(machine.name.source_span()))
            })
            .collect();
        if unreferenced.len() > 1 {
            unreferenced.sort_unstable();
            unreferenced.dedup();
        }
        self.observe(stage, DependencyScope::Build, |owner| {
            unreferenced.is_empty() || unreferenced.binary_search(&span_key(owner)).is_err()
        });
    }

    fn observe(
        &mut self,
        stage: &ParsedStageSources,
        scope: DependencyScope,
        declaration_used: impl Fn(source_text::SourceSpan) -> bool,
    ) {
        let mut incoming: Vec<(AdvisoryKey, ImportUsage)> = Vec::new();
        let syntax = stage.syntax.trees.as_ref();
        let mut last_root_path: Option<(source_text::SourceId, Arc<Path>)> = None;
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
            let shared_path = match &last_root_path {
                Some((last_id, path)) if *last_id == span.source_id => Arc::clone(path),
                _ => {
                    let path: Arc<Path> = Arc::from(file.path.as_ref());
                    last_root_path = Some((span.source_id, Arc::clone(&path)));
                    path
                }
            };
            incoming.push((
                AdvisoryKey {
                    path: shared_path,
                    byte_offset: span.span.start,
                    source: file.source.clone(),
                },
                ImportUsage {
                    alias: Arc::from(alias.as_str(syntax)),
                    used: seen,
                },
            ));
        }
        for deferred in &stage.syntax.deferred {
            let Some(file) = stage.files.get(deferred.id) else {
                continue;
            };
            if !stage.files.source_is_selected(deferred.id) || file.dependency_scope != scope {
                continue;
            }
            let mut shared_path: Option<Arc<Path>> = None;
            if let Some(summary) = deferred.unit.summary_or_compute() {
                if summary.imports.is_empty() {
                    continue;
                }
                let file_path: Arc<Path> = Arc::from(file.path.as_ref());
                incoming.reserve(summary.imports.len());
                for import in &summary.imports {
                    let seen = import.qualifiers.iter().any(|usage| {
                        declaration_used(source_text::SourceSpan::new(
                            deferred.id,
                            usage.declaration,
                        ))
                    });
                    incoming.push((
                        AdvisoryKey {
                            path: Arc::clone(&file_path),
                            byte_offset: import.span.start,
                            source: file.source.clone(),
                        },
                        ImportUsage {
                            alias: Arc::from(import.target.alias.as_ref()),
                            used: seen,
                        },
                    ));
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
                    let file_path = Arc::clone(
                        shared_path.get_or_insert_with(|| Arc::from(file.path.as_ref())),
                    );
                    incoming.push((
                        AdvisoryKey {
                            path: file_path,
                            byte_offset: span.span.start,
                            source: file.source.clone(),
                        },
                        ImportUsage {
                            alias: Arc::from(alias.as_str(unit_syntax)),
                            used: seen,
                        },
                    ));
                }
            }
        }
        self.merge_unsorted_incoming(incoming);
    }

    fn merge_unsorted_incoming(&mut self, mut incoming: Vec<(AdvisoryKey, ImportUsage)>) {
        if incoming.is_empty() {
            return;
        }
        // Stable sort preserves the first-seen alias when identical keys recur.
        if incoming.len() > 1 {
            if !incoming.is_sorted_by(|left, right| left.0 <= right.0) {
                incoming.sort_by(|left, right| left.0.cmp(&right.0));
            }
            let mut write_index = 0usize;
            for read_index in 0..incoming.len() {
                if write_index > 0 && incoming[write_index - 1].0 == incoming[read_index].0 {
                    incoming[write_index - 1].1.used |= incoming[read_index].1.used;
                } else {
                    if write_index != read_index {
                        incoming.swap(write_index, read_index);
                    }
                    if write_index > 0
                        && !Arc::ptr_eq(
                            &incoming[write_index - 1].0.path,
                            &incoming[write_index].0.path,
                        )
                        && incoming[write_index - 1].0.path.as_os_str()
                            == incoming[write_index].0.path.as_os_str()
                    {
                        incoming[write_index].0.path =
                            Arc::clone(&incoming[write_index - 1].0.path);
                    }
                    write_index += 1;
                }
            }
            incoming.truncate(write_index);
        }
        if self.0.is_empty() {
            self.0 = incoming;
        } else {
            merge_sorted_advisories(&mut self.0, &incoming, |existing, row| {
                existing.used |= row.used;
            });
            for index in 1..self.0.len() {
                if !Arc::ptr_eq(&self.0[index - 1].0.path, &self.0[index].0.path)
                    && self.0[index - 1].0.path.as_os_str() == self.0[index].0.path.as_os_str()
                {
                    self.0[index].0.path = Arc::clone(&self.0[index - 1].0.path);
                }
            }
        }
    }

    /// A successfully evaluated Product locator uses the alias in its issuer's file.
    pub fn use_queried_file(&mut self, issuer: &source_admission::SourceFile, name: &str) {
        // `self.0` is sorted by `(path, byte_offset, source)`, so we jump
        // straight to `issuer.path` and stop at the first path boundary.
        let start = self
            .0
            .partition_point(|(key, _)| key.path.as_ref() < issuer.path.as_ref());
        for (key, usage) in &mut self.0[start..] {
            if key.path.as_ref() != issuer.path.as_ref() {
                break;
            }
            if usage.alias.as_ref() == name && key.source == issuer.source {
                usage.used = true;
            }
        }
    }

    pub fn extend(&mut self, other: &Self) {
        merge_sorted_advisories(&mut self.0, &other.0, |existing, incoming| {
            existing.used |= incoming.used;
        });
    }

    pub fn warnings(&self) -> Vec<Diagnostic> {
        self.0
            .iter()
            .filter(|(_, usage)| !usage.used)
            .map(|(key, usage)| {
                let alias = &usage.alias;
                let position = source_text::SourcePosition::of(&key.source, key.byte_offset);
                let mut warning = Diagnostic::warning(format!("unused file import `{alias}`"));
                warning.resolved_location = Some(ResolvedSourceLocation {
                    path: key.path.to_path_buf(),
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
    use std::path::PathBuf;

    #[test]
    fn queried_file_marks_only_matching_path_contents_and_alias() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let path_c = PathBuf::from("c.omg");
        let src_a = source_files::SlabStr::from("use x.omg as x;");
        let src_b = source_files::SlabStr::from("use y.omg as y;\nuse z.omg as z;");
        let src_c = source_files::SlabStr::from("use w.omg as w;");

        let mut advisories = FileImportAdvisories::default();
        advisories.upsert_import_ref(&path_c, 0, &src_c, "w", false);
        advisories.upsert_import_ref(&path_b, 16, &src_b, "z", false);
        advisories.upsert_import_ref(&path_a, 0, &src_a, "x", false);
        advisories.upsert_import_ref(&path_b, 0, &src_b, "y", false);

        let issuer = SourceFile {
            source_id: SourceId(1),
            path: path_b.clone().into_boxed_path(),
            package_root: Path::new(".").into(),
            source: src_b.clone(),
            origin: SourceOrigin::User,
            package_identity: None,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Build,
        };
        advisories.use_queried_file(&issuer, "z");

        assert_eq!(advisories.0.len(), 4);
        assert!(!advisories.0[0].1.used);
        assert!(!advisories.0[1].1.used);
        assert!(advisories.0[2].1.used);
        assert!(!advisories.0[3].1.used);

        let mut stage_two = FileImportAdvisories::default();
        stage_two.upsert_import_ref(&path_a, 0, &src_a, "x", true);
        advisories.extend(&stage_two);
        assert!(advisories.0[0].1.used);
        assert_eq!(advisories.warnings().len(), 2);
    }

    #[test]
    fn same_path_and_offset_with_different_contents_remain_distinct() {
        let path = PathBuf::from("a.omg");
        let first = source_files::SlabStr::from("use x.omg as x;");
        let second = source_files::SlabStr::from("use y.omg as x;");
        let mut imports = FileImportAdvisories::default();
        imports.upsert_import_ref(&path, 0, &second, "x", false);
        imports.upsert_import_ref(&path, 0, &first, "x", false);
        let issuer = SourceFile {
            source_id: SourceId(9),
            path: path.into_boxed_path(),
            package_root: Path::new(".").into(),
            source: first,
            origin: SourceOrigin::User,
            package_identity: None,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Build,
        };
        imports.use_queried_file(&issuer, "x");
        assert_eq!(imports.0.len(), 2);
        assert!(imports.0[0].1.used);
        assert!(!imports.0[1].1.used);
    }

    #[test]
    fn interleaved_imports_share_paths_and_merge_usage_without_losing_late_rows() {
        let path = std::path::Path::new("library.omg");
        let source = source_files::SlabStr::from("use a.omg;\n".repeat(32));
        let mut left = FileImportAdvisories::default();
        let mut right = FileImportAdvisories::default();
        for index in 0..32 {
            let table = if index % 2 == 0 {
                &mut left
            } else {
                &mut right
            };
            table.upsert_import_ref(path, index * 11, &source, "a", false);
        }
        right.upsert_import_ref(path, 0, &source, "other", true);
        assert!(Arc::ptr_eq(&left.0[0].0.path, &left.0[15].0.path));
        left.extend(&right);
        assert_eq!(left.0.len(), 32);
        assert_eq!(left.0[0].1.alias.as_ref(), "a");
        assert!(left.0[0].1.used);
        assert!(
            left.0
                .iter()
                .enumerate()
                .all(|(index, (key, _))| key.byte_offset == index * 11)
        );
        let storage = left.0.as_ptr();
        left.extend(&right);
        assert_eq!(left.0.as_ptr(), storage);
        let warnings = left.warnings();
        assert_eq!(warnings.len(), 31);
        assert_eq!(
            warnings
                .last()
                .unwrap()
                .resolved_location
                .as_ref()
                .unwrap()
                .line,
            32
        );
    }

    #[test]
    fn observe_build_from_side_tables_marks_used_and_unused_build_imports() {
        let build_id = SourceId(0);
        let files = crate::source_inputs::SourceMap::from_files(vec![SourceFile {
            source_id: build_id,
            path: Path::new("build.omg").into(),
            package_root: Path::new(".").into(),
            source: source_files::SlabStr::from(
                "use helper.omg as helper;\nuse unused.omg as unused;\nmachine build_entry() -> u64 reaches none { |helper|::value() }\n",
            ),
            origin: SourceOrigin::User,
            package_identity: None,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Build,
        }]);
        let stage = ParsedStageSources::parse(Arc::new(files), vec![build_id], Vec::new())
            .expect("Build stage sources parse");

        let syntax = stage.syntax.trees.as_ref();
        let dense_index = syntax_trees::DenseSyntaxIndex::from_trees(syntax);
        let mut prepared = prepared_source::side_table::PreparedSideTable::default();
        // Register `build_entry` as prepared/specialized without touching TypedTrees.
        for &handle in syntax.root_item_handles() {
            if let Item::Machine(machine) = syntax.root_item(handle)
                && machine.name.as_str(syntax) == "build_entry"
            {
                let slot = dense_index
                    .items
                    .slot_index(handle)
                    .expect("machine item slot");
                prepared
                    .specs
                    .push(prepared_source::side_table::SpecializationEntry {
                        enclosing_method: None,
                        declaration_symbol_id: 1,
                        declaration_index: slot,
                        is_nested: false,
                        type_args: prepared_source::side_table::DenseSliceRange::default(),
                        type_arg_refs: prepared_source::side_table::DenseSliceRange::default(),
                        key_hash: 0,
                        body_expression_base: 0,
                        body_expression_count: 0,
                        specialized_types: prepared_source::side_table::DenseSliceRange::default(),
                        specialized_symbols: prepared_source::side_table::DenseSliceRange::default(
                        ),
                        specialized_coercions:
                            prepared_source::side_table::DenseSliceRange::default(),
                        specialized_consts: prepared_source::side_table::DenseSliceRange::default(),
                    });
            }
        }

        let mut advisories = FileImportAdvisories::default();
        advisories.observe_build_from_side_tables(&stage, &dense_index, &prepared);
        let warnings = advisories.warnings();
        assert_eq!(warnings.len(), 1, "only `unused` should warn: {warnings:?}");
        assert!(warnings[0].message.contains("unused file import `unused`"));
    }

    #[test]
    fn merge_unsorted_incoming_preserves_order_first_alias_usage_and_path_sharing() {
        let path_a = PathBuf::from("alpha.omg");
        let path_b = PathBuf::from("beta.omg");
        let src_a = source_files::SlabStr::from("use x.omg as x;\nuse y.omg as y;");
        let src_b = source_files::SlabStr::from("use z.omg as z;");

        let mut advisories = FileImportAdvisories::default();
        advisories.merge_unsorted_incoming(vec![
            (
                AdvisoryKey::new(&path_b, 0, &src_b),
                ImportUsage {
                    alias: Arc::from("z"),
                    used: false,
                },
            ),
            (
                AdvisoryKey::new(&path_a, 16, &src_a),
                ImportUsage {
                    alias: Arc::from("y"),
                    used: true,
                },
            ),
            (
                AdvisoryKey::new(&path_a, 0, &src_a),
                ImportUsage {
                    alias: Arc::from("first_x"),
                    used: false,
                },
            ),
            (
                AdvisoryKey::new(&path_a, 0, &src_a),
                ImportUsage {
                    alias: Arc::from("second_x"),
                    used: true,
                },
            ),
        ]);
        assert_eq!(advisories.0.len(), 3);
        assert_eq!(advisories.0[0].0.path.as_ref(), path_a.as_path());
        assert_eq!(advisories.0[0].0.byte_offset, 0);
        assert_eq!(advisories.0[0].1.alias.as_ref(), "first_x");
        assert!(advisories.0[0].1.used);
        assert_eq!(advisories.0[1].0.byte_offset, 16);
        assert!(Arc::ptr_eq(
            &advisories.0[0].0.path,
            &advisories.0[1].0.path
        ));
        assert_eq!(advisories.0[2].0.path.as_ref(), path_b.as_path());
        assert!(!advisories.0[2].1.used);

        // Merge a second unsorted batch touching both existing and new offsets.
        advisories.merge_unsorted_incoming(vec![
            (
                AdvisoryKey::new(&path_b, 0, &src_b),
                ImportUsage {
                    alias: Arc::from("late_z"),
                    used: true,
                },
            ),
            (
                AdvisoryKey::new(&path_a, 32, &src_a),
                ImportUsage {
                    alias: Arc::from("w"),
                    used: false,
                },
            ),
        ]);
        assert_eq!(advisories.0.len(), 4);
        assert!(Arc::ptr_eq(
            &advisories.0[0].0.path,
            &advisories.0[2].0.path
        ));
        assert_eq!(advisories.0[3].1.alias.as_ref(), "z");
        assert!(advisories.0[3].1.used);
    }
}
