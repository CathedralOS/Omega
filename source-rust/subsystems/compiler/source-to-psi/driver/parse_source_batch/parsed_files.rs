// Holds invocation-local `SourceSyntax` forests, deferred retained parses, canonical file/root ordering, and authored import summaries.

use arena::{Arena, HandleSpan};
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{DependencyScope, SourceOrigin};
use source_text::{SourceId, SourceSpan};
use std::{path::PathBuf, sync::Arc};
use syntax_trees::{SyntaxTrees, item::Item};

use std::sync::OnceLock;

// @Volatile: bump when `SourceSyntax`, `SyntaxTrees`, or `ParsedFile` wire layout changes.
const SOURCE_SYNTAX_FORMAT: &[u8] = b"OmegaSourceSyntax5";

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) struct RetainedParseSummary {
    pub(crate) imports: Vec<SourceImport>,
    pub(crate) build_machines: Vec<source_text::Span>,
    pub(crate) build_data: bool,
    pub(crate) item_identities: Vec<(u8, Vec<(String, u64, u64)>)>,
    pub(crate) float_literal_spans: Vec<source_text::Span>,
    pub(crate) free_machines: Vec<(String, source_text::Span)>,
    pub(crate) declares_operator_family: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct EncodedSyntaxPayload {
    pub(crate) digest: [u8; 32],
    pub(crate) bytes: Arc<[u8]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DeferredParsedUnit {
    pub(crate) id: SourceId,
    pub(crate) path: PathBuf,
    pub(crate) source: Arc<str>,
    pub(crate) scope: DependencyScope,
    pub(crate) origin: Option<SourceOrigin>,
    pub(crate) unit: Arc<RetainedSourceParse>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceSyntax {
    pub(crate) trees: Arc<SyntaxTrees>, // Materialized syntax forest shared across stages until mutated via `Arc::make_mut`.
    files: Vec<ParsedFile>, // Admitted file metadata paired with root handles (empty handles while deferred).
    pub(crate) deferred: Vec<DeferredParsedUnit>, // Retained units whose relocation into `trees` is postponed until needed.
}

impl record_storage::Record for SourceSyntax {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.extend(SOURCE_SYNTAX_FORMAT)?;
        if self.deferred.is_empty() {
            (*self.trees).write(output)?;
            self.files.write(output)
        } else {
            let mut materialized = self.clone();
            materialized
                .materialize_all_deferred(&mut artifacts::compile_timings::CompileTimings::default())
                .map_err(|_| output.error("deferred syntax materialization failed"))?;
            (*materialized.trees).write(output)?;
            materialized.files.write(output)
        }
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let format = input.take(SOURCE_SYNTAX_FORMAT.len())?;
        if format != SOURCE_SYNTAX_FORMAT {
            return Err(input.error("unsupported SourceSyntax record format"));
        }
        let trees = Arc::new(SyntaxTrees::read(input)?);
        let files = Vec::<ParsedFile>::read(input)?;
        Ok(Self {
            trees,
            files,
            deferred: Vec::new(),
        })
    }
}

/// File and item coordinates issued together by the parser.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct ParsedFile {
    id: SourceId,
    path: PathBuf,
    source: Arc<str>,
    scope: DependencyScope,
    origin: Option<SourceOrigin>,
    items: SourceItems,
}

impl SourceSyntax {
    /// Tear down deferred parse units and uniquely-owned syntax tables concurrently.
    pub fn parallel_drop(self) {
        let Self {
            trees,
            files,
            deferred,
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(deferred);
            drop(trees);
            drop(files);
            return;
        }
        use worker_budget::prelude::*;
        worker_budget::join(
            || deferred.into_par_iter().for_each(drop),
            || {
                worker_budget::join(
                    || {
                        if let Ok(syntax_trees) = Arc::try_unwrap(trees) {
                            let syntax_trees::SyntaxTrees {
                                source_id: _,
                                roots,
                                tables,
                            } = syntax_trees;
                            let syntax_trees::SyntaxTreeTables {
                                text,
                                items,
                                expressions,
                                statements,
                                type_references,
                            } = tables;
                            worker_budget::join(
                                || {
                                    worker_budget::join(|| drop(expressions), || drop(items));
                                },
                                || {
                                    worker_budget::join(
                                        || drop(statements),
                                        || {
                                            drop(type_references);
                                            drop(text);
                                            drop(roots);
                                        },
                                    );
                                },
                            );
                        }
                    },
                    || drop(files),
                );
            },
        );
    }

    #[cfg(feature = "test-support")]
    pub fn record_bytes(&self) -> Result<Vec<u8>, record_storage::RecordError> {
        if self.deferred.is_empty() {
            record_storage::encode(self.trees.as_ref(), record_storage::RecordLimits::default())
        } else {
            let trees = self.clone().into_trees();
            record_storage::encode(&trees, record_storage::RecordLimits::default())
        }
    }

    #[cfg(feature = "test-support")]
    pub fn root_item_count(&self) -> usize {
        self.trees.root_item_count()
            + self
                .deferred
                .iter()
                .map(|unit| unit.unit.root_item_count())
                .sum::<usize>()
    }

    #[cfg(feature = "test-support")]
    pub fn into_trees(mut self) -> SyntaxTrees {
        if !self.deferred.is_empty() {
            let _ = self.materialize_all_deferred(
                &mut artifacts::compile_timings::CompileTimings::default(),
            );
        }
        Arc::unwrap_or_clone(self.trees)
    }
    pub fn new(source: SourceId) -> Self {
        Self {
            trees: Arc::new(SyntaxTrees::new(source)),
            files: Vec::new(),
            deferred: Vec::new(),
        }
    }
    pub fn primary_source(&self) -> SourceId {
        self.trees.source_id
    }
    pub fn set_primary_source(&mut self, source: SourceId) {
        if self.trees.source_id != source {
            Arc::make_mut(&mut self.trees).source_id = source;
        }
    }
    pub fn share_pages(&mut self) {
        if let Some(trees) = Arc::get_mut(&mut self.trees) {
            trees.share_pages();
        }
    }
    pub(super) fn retain_deferred(
        &mut self,
        file: &source_files::LoadedSource,
        unit: Arc<RetainedSourceParse>,
    ) -> ParsedSourceSummary {
        let mut summary = if let Some(retained_summary) = unit.summary_or_compute() {
            ParsedSourceSummary {
                source_id: file.source_id,
                path: file.path.clone(),
                source: Arc::clone(&file.source),
                origin: file.origin,
                root_items: SourceItems {
                    handles: Vec::new(),
                    build_machines: retained_summary.build_machines.clone(),
                    build_data: retained_summary.build_data,
                },
                imports: retained_summary.imports.clone(),
                scope: file.scope,
            }
        } else {
            let parsed = unit
                .parsed_unit()
                .expect("fresh retained parse always has decoded syntax");
            ParsedSourceSummary::project_unit(
                file.source_id,
                &file.path,
                &file.source,
                file.origin,
                file.scope,
                &parsed.root_items,
                &parsed.import_root_range,
                &parsed.syntax,
            )
        };
        // The retained parse has its own syntax tree. Its handles become part
        // of the assembled tree only when materialization relocates them.
        summary.root_items.handles.clear();
        self.files.push(ParsedFile {
            id: summary.source_id,
            path: summary.path.clone(),
            source: Arc::clone(&summary.source),
            scope: summary.scope,
            origin: summary.origin,
            items: summary.root_items.clone(),
        });
        self.deferred.push(DeferredParsedUnit {
            id: file.source_id,
            path: file.path.clone(),
            source: Arc::clone(&file.source),
            scope: file.scope,
            origin: file.origin,
            unit,
        });
        summary
    }

    pub(crate) fn materialize_all_deferred(
        &mut self,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<Vec<(SourceId, Vec<syntax_trees::item::ItemHandle>)>, Vec<Diagnostic>> {
        if self.deferred.is_empty() {
            return Ok(Vec::new());
        }
        let deferred = std::mem::take(&mut self.deferred);
        let mut loaded = Vec::with_capacity(deferred.len());
        let mut units = Vec::with_capacity(deferred.len());
        for entry in deferred {
            loaded.push(source_files::LoadedSource {
                source_id: entry.id,
                path: entry.path,
                source: entry.source,
                origin: entry.origin,
                scope: entry.scope,
            });
            units.push(Some(entry.unit));
        }
        let mut parsed = super::SourceInput(loaded.into_iter().collect())
            .append_reusing_arcs_eager(Arc::make_mut(&mut self.trees), timings, units)?;
        let relocated: Vec<(SourceId, Vec<syntax_trees::item::ItemHandle>)> = parsed
            .sources
            .span_mut_or_empty(parsed.batch)
            .iter_mut()
            .map(|unit| (unit.source_id, std::mem::take(&mut unit.root_items)))
            .collect();
        if relocated.len() <= 4 {
            for (source_id, handles) in &relocated {
                if let Some(file) = self.files.iter_mut().find(|file| file.id == *source_id) {
                    file.items.handles = handles.clone();
                }
            }
        } else {
            let mut relocated_order: Vec<(usize, usize)> = relocated
                .iter()
                .enumerate()
                .map(|(index, (source_id, _))| (source_id.0, index))
                .collect();
            if !relocated_order.is_sorted_by_key(|&(id, _)| id) {
                relocated_order.sort_unstable_by_key(|&(id, _)| id);
            }
            for file in &mut self.files {
                if let Ok(found) = relocated_order.binary_search_by_key(&file.id.0, |&(id, _)| id) {
                    file.items.handles = relocated[relocated_order[found].1].1.clone();
                }
            }
        }
        Ok(relocated)
    }

    pub(crate) fn materialize_deferred(
        &mut self,
        files: &crate::source_inputs::SourceMap,
        source_items: &mut [(SourceId, SourceItems)],
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.deferred.is_empty() {
            return Ok(());
        }
        let mut relocated = self.materialize_all_deferred(timings)?;
        if relocated.len() <= 4 {
            for (source_id, handles) in relocated {
                if let Some((_, items)) = source_items.iter_mut().find(|(id, _)| *id == source_id) {
                    items.handles = handles;
                }
            }
        } else {
            if !relocated.is_sorted_by_key(|(id, _)| id.0) {
                relocated.sort_unstable_by_key(|(id, _)| id.0);
            }
            for (source_id, items) in source_items.iter_mut() {
                if let Ok(found) = relocated.binary_search_by_key(&source_id.0, |(id, _)| id.0) {
                    items.handles = std::mem::take(&mut relocated[found].1);
                }
            }
        }
        self.canonicalize_tree_roots(files, source_items)
    }

    pub(super) fn retain_batch(
        &mut self,
        parsed: syntax_trees::ParsedSources,
    ) -> ParsedSourceBatch {
        let batch = ParsedSourceBatch::project(parsed, &self.trees);
        self.files.extend(
            batch
                .sources
                .span_or_empty(batch.batch)
                .iter()
                .map(|unit| ParsedFile {
                    id: unit.source_id,
                    path: unit.path.clone(),
                    source: Arc::clone(&unit.source),
                    scope: unit.scope,
                    origin: unit.origin,
                    items: unit.root_items.clone(),
                }),
        );
        batch
    }

    pub(crate) fn take_selected_items(
        &mut self,
        files: &crate::source_inputs::SourceMap,
    ) -> Result<Vec<(SourceId, SourceItems)>, Vec<Diagnostic>> {
        // Strictly increasing source IDs are unique. Only out-of-order batches
        // need a bit per admitted file, indexed after checking the source ID.
        let mut seen = if self.files.is_sorted_by(|a, b| a.id.0 < b.id.0) {
            Vec::new()
        } else {
            vec![0u64; files.len().div_ceil(64)]
        };
        let mut items = Vec::with_capacity(self.files.len());
        for unit in self.files.drain(..) {
            let selected = files.get(unit.id).is_some_and(|file| {
                files.source_is_selected(unit.id)
                    && file.path == unit.path
                    && file.source == unit.source
                    && file.dependency_scope == unit.scope
                    && Some(file.origin) == unit.origin
            });
            let duplicate = if selected && !seen.is_empty() {
                let word = &mut seen[unit.id.0 / 64];
                let bit = 1u64 << (unit.id.0 % 64);
                let already_seen = *word & bit != 0;
                *word |= bit;
                already_seen
            } else {
                false
            };
            if !selected || duplicate {
                return Err(vec![
                    Diagnostic::error(format!(
                        "parsed file {} does not match its selected source occurrence",
                        unit.path.display()
                    ))
                    .with_refusal_kind(DriverRefusalKind::ParsedSourceMismatch),
                ]);
            }
            items.push((unit.id, unit.items));
        }
        if items.len() != files.selected_files().count() {
            return Err(vec![
                Diagnostic::error("selected source is missing from the parsed stage")
                    .with_refusal_kind(DriverRefusalKind::ParsedSourceMismatch),
            ]);
        }
        drop(seen);
        self.canonicalize_file_order(files, &mut items)?;
        Ok(items)
    }

    /// Put the files, and the root items resolution walks, in the order of
    /// each file's package and logical filename instead of the order the
    /// loader met them. Resolution, typing and lowering number declarations,
    /// record types and identities in the order they meet root items, so
    /// without this the same program captured in another order publishes
    /// other numbers (`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`, "Canonical
    /// form": unordered sets are sorted by stable identity). Items keep their
    /// written order within a file.
    fn canonicalize_file_order(
        &mut self,
        files: &crate::source_inputs::SourceMap,
        items: &mut [(SourceId, SourceItems)],
    ) -> Result<(), Vec<Diagnostic>> {
        // Admission already owns the logical names. A file without one (such
        // as the default Build) falls back to its path.
        let key = |id: SourceId| {
            let file = files.get(id).expect("validated selected file");
            let name = files
                .logical_filename(id)
                .and_then(Result::ok)
                .unwrap_or_default();
            (file.package_identity.as_ref(), name, file.path.as_path())
        };
        if items.len() <= 1 || items.is_sorted_by_key(|(id, _)| key(*id)) {
            return Ok(());
        }
        // Sort only positions. The original position breaks ties, so equal
        // keys keep capture order even with an unstable sort.
        let mut order: Vec<_> = (0..items.len()).collect();
        order.sort_unstable_by_key(|&position| (key(items[position].0), position));
        // Follow each cycle from destination to source. A fixed point marks
        // a row already in place and needs no separate visited table.
        for start in 0..order.len() {
            let mut destination = start;
            while order[destination] != start {
                let source = order[destination];
                items.swap(destination, source);
                order[destination] = destination;
                destination = source;
            }
            order[destination] = destination;
        }
        drop(order);
        self.canonicalize_tree_roots(files, items)
    }

    fn canonicalize_tree_roots(
        &mut self,
        _files: &crate::source_inputs::SourceMap,
        sorted: &[(SourceId, SourceItems)],
    ) -> Result<(), Vec<Diagnostic>> {
        // Each file's rank in the canonical order, looked up by its source,
        // for the root lists that record a span instead of their file.
        let mut ranks: Vec<(usize, usize)> = sorted
            .iter()
            .enumerate()
            .map(|(rank, (id, _))| (id.0, rank))
            .collect();
        if ranks.len() > 1 && !ranks.is_sorted() {
            ranks.sort_unstable();
        }
        let rank_of = |source: SourceId| {
            ranks
                .binary_search_by_key(&source.0, |(id, _)| *id)
                .map_or(usize::MAX, |found| ranks[found].1)
        };

        let mut deferred_ids: Vec<usize> = self.deferred.iter().map(|unit| unit.id.0).collect();
        if deferred_ids.len() > 1 && !deferred_ids.is_sorted() {
            deferred_ids.sort_unstable();
        }
        // Each root item's file rank, looked up by its handle. An item no
        // parsed file lists keeps its place after the files' items.
        // Skip deferred units whose handles belong to their standalone syntax trees.
        let mut item_ranks: Vec<((u32, u32), usize)> = sorted
            .iter()
            .enumerate()
            .filter(|(_, (id, _))| deferred_ids.binary_search(&id.0).is_err())
            .flat_map(|(rank, (_, file))| {
                file.handles
                    .iter()
                    .map(move |handle| ((handle.generation(), handle.arena_index()), rank))
            })
            .collect();
        if item_ranks.len() > 1 && !item_ranks.is_sorted() {
            item_ranks.sort_unstable();
        }
        let item_rank = |handle: &syntax_trees::item::ItemHandle| {
            item_ranks
                .binary_search_by_key(&(handle.generation(), handle.arena_index()), |row| row.0)
                .map_or(usize::MAX, |found| item_ranks[found].1)
        };
        let items_need_sort =
            self.trees.roots.items.len() > 1 && !self.trees.roots.items.is_sorted_by_key(item_rank);
        let math_need_sort = self.trees.roots.mathematical_definitions.len() > 1
            && !self
                .trees
                .roots
                .mathematical_definitions
                .is_sorted_by_key(|handle| {
                    rank_of(
                        self.trees
                            .tables
                            .items
                            .mathematical_definition(*handle)
                            .name
                            .source_span()
                            .source_id,
                    )
                });
        let probes_need_sort = self.trees.roots.constant_extent_probes.len() > 1
            && !self
                .trees
                .roots
                .constant_extent_probes
                .is_sorted_by_key(|(expression, _)| {
                    rank_of(
                        self.trees
                            .tables
                            .expressions
                            .source_span(*expression)
                            .source_id,
                    )
                });
        if !items_need_sort && !math_need_sort && !probes_need_sort {
            return Ok(());
        }
        let trees = Arc::make_mut(&mut self.trees);
        let roots = &mut trees.roots;
        if items_need_sort {
            roots.items.sort_by_cached_key(item_rank);
        }
        let tables = &trees.tables;
        if math_need_sort {
            roots.mathematical_definitions.sort_by_cached_key(|handle| {
                rank_of(
                    tables
                        .items
                        .mathematical_definition(*handle)
                        .name
                        .source_span()
                        .source_id,
                )
            });
        }
        if probes_need_sort {
            roots
                .constant_extent_probes
                .sort_by_cached_key(|(expression, _)| {
                    rank_of(tables.expressions.source_span(*expression).source_id)
                });
        }
        Ok(())
    }

    pub fn float_literal_spans(&self) -> impl Iterator<Item = SourceSpan> + '_ {
        let materialized = self
            .trees
            .tables
            .expressions
            .iter_expressions()
            .filter(|(_, node)| matches!(node, syntax_trees::expression::ExpressionNode::Float(_)))
            .map(|(handle, _)| self.trees.tables.expressions.source_span(handle));
        let deferred = self.deferred.iter().flat_map(|unit| {
            let source_id = unit.id;
            let spans: &[source_text::Span] = unit
                .unit
                .summary_or_compute()
                .map_or(&[], |summary| summary.float_literal_spans.as_slice());
            spans
                .iter()
                .map(move |span| SourceSpan::new(source_id, *span))
        });
        materialized.chain(deferred)
    }
}

/// Parser-issued roots. Acquisition can retain them, but cannot fabricate or
/// edit a declaration through them. Build vocabulary discovery uses summaries.
#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct SourceItems {
    pub(crate) handles: Vec<syntax_trees::item::ItemHandle>,
    build_machines: Vec<source_text::Span>,
    build_data: bool,
}
impl SourceItems {
    pub fn build_machines(&self) -> &[source_text::Span] {
        &self.build_machines
    }
    pub fn declares_build_data(&self) -> bool {
        self.build_data
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct SourceImport {
    pub ordinal: usize,
    pub span: source_text::Span,
    pub target: SourceImportTarget,
    // A summary can be read before the syntax page is materialized.
    pub qualifiers: Box<[syntax_trees::item::FileQualifier]>,
}

impl SourceImport {
    /// A symbolic operand of core field/parameter reflection may be a Product
    /// query. Only an ordinary Build reference makes a host binding mandatory.
    pub fn requires_build_binding(&self) -> bool {
        self.build_use_owners().next().is_some()
    }

    pub fn build_use_owners(&self) -> impl Iterator<Item = source_text::Span> + '_ {
        self.qualifiers
            .iter()
            .filter(|usage| usage.role == syntax_trees::item::FileQualifierRole::Code)
            .map(|usage| usage.declaration)
    }

    /// A Product description inspects declarations. The receiving stage later
    /// selects the implementation with its own fixed source and bindings.
    pub fn used_in_declaration_query(&self, scope: source_provenance::DependencyScope) -> bool {
        match scope {
            source_provenance::DependencyScope::Product => {
                self.qualifiers.iter().any(|usage| !usage.in_machine_body)
            }
            source_provenance::DependencyScope::Build => self.used_in(scope),
        }
    }

    pub fn used_in(&self, scope: source_provenance::DependencyScope) -> bool {
        use syntax_trees::item::FileQualifierRole;
        match scope {
            source_provenance::DependencyScope::Product => !self.qualifiers.is_empty(),
            source_provenance::DependencyScope::Build => {
                self.qualifiers.iter().any(|usage| match usage.role {
                    FileQualifierRole::Code => true,
                    FileQualifierRole::Product => false,
                    // A supplied Build package can own an ordinarily reflected declaration.
                    // A Product description alone does not import a local file into Build.
                    FileQualifierRole::Description => self.target.root.is_some(),
                })
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub struct SourceImportTarget {
    pub root: Option<String>,
    /// The admitted logical filename always uses slash separators.
    pub path: String,
    pub alias: String,
}

impl std::fmt::Display for SourceImportTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(root) = &self.root {
            write!(f, "{{{root}}}/")?;
        }
        write!(f, "{} as {}", self.path, self.alias)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParsedSourceSummary {
    pub source_id: SourceId,
    pub path: PathBuf,
    pub source: Arc<str>,
    pub origin: Option<SourceOrigin>,
    pub root_items: SourceItems,
    pub imports: Vec<SourceImport>,
    pub scope: DependencyScope,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParsedSourceBatch {
    pub sources: Arena<ParsedSourceSummary>,
    pub batch: HandleSpan<ParsedSourceSummary>,
}
fn format_import_path(
    syntax: &SyntaxTrees,
    components: arena::HandleSpan<syntax_trees::identifier::Identifier>,
) -> String {
    let members = syntax.items.identifier_path_members(components);
    let total_len: usize = members
        .iter()
        .map(|name| name.as_str(syntax).len())
        .sum::<usize>()
        + members.len().saturating_sub(1)
        + 4;
    let mut path = String::with_capacity(total_len);
    for (member_index, name) in members.iter().enumerate() {
        if member_index > 0 {
            path.push('/');
        }
        path.push_str(name.as_str(syntax));
    }
    path.push_str(".omg");
    path
}

fn project_imports(
    unit_root_items: &[syntax_trees::item::ItemHandle],
    import_root_range: &std::ops::Range<usize>,
    syntax: &SyntaxTrees,
) -> Vec<SourceImport> {
    unit_root_items[import_root_range.clone()]
        .iter()
        .enumerate()
        .filter_map(|(offset, handle)| match syntax.root_item(*handle) {
            Item::Use(import) => Some(SourceImport {
                ordinal: import_root_range.start + offset,
                span: import.span.span,
                target: SourceImportTarget {
                    root: import
                        .root
                        .as_ref()
                        .map(|name| name.as_str(syntax).to_owned()),
                    path: format_import_path(syntax, import.components),
                    alias: import.alias.as_str(syntax).to_owned(),
                },
                qualifiers: syntax.items.file_qualifiers(import.qualifiers).into(),
            }),
            _ => None,
        })
        .collect()
}

impl ParsedSourceSummary {
    pub(super) fn project_unit(
        source_id: SourceId,
        path: &std::path::Path,
        source: &Arc<str>,
        origin: Option<SourceOrigin>,
        scope: DependencyScope,
        unit_root_items: &[syntax_trees::item::ItemHandle],
        import_root_range: &std::ops::Range<usize>,
        syntax: &SyntaxTrees,
    ) -> Self {
        let imports = project_imports(unit_root_items, import_root_range, syntax);
        let mut root_items = SourceItems {
            handles: unit_root_items.to_vec(),
            ..Default::default()
        };
        for handle in unit_root_items {
            match syntax.root_item(*handle) {
                Item::Machine(machine)
                    if machine.attached_data.is_none()
                        && machine.name.as_str(syntax) == "build" =>
                {
                    root_items
                        .build_machines
                        .push(machine.name.source_span().span)
                }
                Item::Data(data) if data.name.as_str(syntax) == "BuildPlan" => {
                    root_items.build_data = true
                }
                _ => {}
            }
        }
        Self {
            source_id,
            path: path.to_path_buf(),
            source: Arc::clone(source),
            origin,
            root_items,
            imports,
            scope,
        }
    }
}

impl ParsedSourceBatch {
    pub(super) fn from_summaries(summaries: Vec<ParsedSourceSummary>) -> Self {
        let mut sources = Arena::with_capacity(summaries.len());
        let batch = sources.insert_many(summaries);
        Self { sources, batch }
    }

    fn project(parsed: syntax_trees::ParsedSources, syntax: &SyntaxTrees) -> Self {
        let summaries = parsed
            .sources
            .span_or_empty(parsed.batch)
            .iter()
            .map(|unit| {
                ParsedSourceSummary::project_unit(
                    unit.source_id,
                    &unit.path,
                    &unit.source,
                    unit.origin,
                    unit.scope,
                    &unit.root_items,
                    &unit.import_root_range,
                    syntax,
                )
            })
            .collect();
        Self::from_summaries(summaries)
    }
}

#[derive(Debug)]
pub struct RetainedSourceParse {
    source: Arc<str>,
    summary: OnceLock<RetainedParseSummary>, // Populated eagerly on disk hits or lazily on first summary query.
    decoded: OnceLock<syntax_trees::ParsedUnit>, // Populated eagerly on fresh parses or lazily from `encoded_syntax` on materialization.
    encoded_syntax: Option<EncodedSyntaxPayload>, // Digest-verified disk payload kept until `decoded` is demanded.
}

impl Clone for RetainedSourceParse {
    fn clone(&self) -> Self {
        let summary = OnceLock::new();
        if let Some(retained) = self.summary.get() {
            let _ = summary.set(retained.clone());
        }
        let decoded = OnceLock::new();
        if let Some(unit) = self.decoded.get() {
            let _ = decoded.set(unit.clone());
        }
        Self {
            source: Arc::clone(&self.source),
            summary,
            decoded,
            encoded_syntax: self.encoded_syntax.clone(),
        }
    }
}

impl PartialEq for RetainedSourceParse {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
            && self.decoded.get() == other.decoded.get()
            && self.encoded_syntax == other.encoded_syntax
            && (self.encoded_syntax.is_none() || self.summary.get() == other.summary.get())
    }
}

impl Eq for RetainedSourceParse {}

impl record_storage::Record for RetainedSourceParse {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let unit = self
            .parsed_unit()
            .map_err(|_| output.error("retained source parse failed verification"))?;
        unit.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let unit = syntax_trees::ParsedUnit::read(input)?;
        Ok(Self::from_unit(unit))
    }
}

impl RetainedSourceParse {
    pub(crate) fn from_unit(unit: syntax_trees::ParsedUnit) -> Self {
        let source = Arc::clone(&unit.source);
        let decoded = OnceLock::new();
        let _ = decoded.set(unit);
        Self {
            source,
            summary: OnceLock::new(),
            decoded,
            encoded_syntax: None,
        }
    }

    pub(crate) fn from_summary_and_encoded(
        source: Arc<str>,
        retained_summary: RetainedParseSummary,
        encoded_syntax: EncodedSyntaxPayload,
    ) -> Self {
        let summary = OnceLock::new();
        let _ = summary.set(retained_summary);
        Self {
            source,
            summary,
            decoded: OnceLock::new(),
            encoded_syntax: Some(encoded_syntax),
        }
    }

    pub(crate) fn source(&self) -> &Arc<str> {
        &self.source
    }

    pub(crate) fn summary(&self) -> Option<&RetainedParseSummary> {
        self.summary.get()
    }

    pub(crate) fn summary_or_compute(&self) -> Option<&RetainedParseSummary> {
        if let Some(retained) = self.summary.get() {
            return Some(retained);
        }
        let computed = self.compute_summary()?;
        let _ = self.summary.set(computed);
        self.summary.get()
    }

    pub(crate) fn compute_summary(&self) -> Option<RetainedParseSummary> {
        if let Some(summary) = self.summary.get() {
            return Some(summary.clone());
        }
        let unit = self.parsed_unit().ok()?;
        let syntax = &unit.syntax;
        let imports = project_imports(&unit.root_items, &unit.import_root_range, syntax);
        let mut build_machines = Vec::new();
        let mut build_data = false;
        let mut free_machines = Vec::new();
        let mut declares_operator_family = false;
        let id_tuple = |ident: &syntax_trees::identifier::Identifier| {
            let span = ident.source_span();
            (
                ident.as_str(syntax).to_owned(),
                span.span.start as u64,
                span.span.end as u64,
            )
        };
        let path_tuples = |span: arena::HandleSpan<syntax_trees::identifier::Identifier>| {
            syntax
                .tables
                .items
                .identifier_path_members(span)
                .iter()
                .map(id_tuple)
                .collect()
        };
        let mut item_identities = Vec::with_capacity(unit.root_items.len());
        for &handle in &unit.root_items {
            let item = syntax.root_item(handle);
            let identity = match item {
                Item::Capability(item) => (0u8, vec![id_tuple(&item.name)]),
                Item::Conformance(item) => (1, vec![id_tuple(&item.trait_name)]),
                Item::Const(item) => (2, vec![id_tuple(&item.declaration.name)]),
                Item::Data(item) => (3, vec![id_tuple(&item.name)]),
                Item::Domain(item) => (4, vec![id_tuple(&item.name)]),
                Item::Measure(item) => (5, path_tuples(item.name)),
                Item::Package(item) => (6, path_tuples(item.path)),
                Item::Use(item) => (8, vec![id_tuple(&item.alias)]),
                Item::Machine(item) => (9, vec![id_tuple(&item.name)]),
                Item::Trait(item) => (10, vec![id_tuple(&item.name)]),
                Item::TypeAlias(item) => (11, vec![id_tuple(&item.name)]),
            };
            item_identities.push(identity);
            match item {
                Item::Machine(machine) => {
                    if machine.spelling.is_some() {
                        declares_operator_family = true;
                    }
                    if machine.attached_data.is_none() {
                        let name = machine.name.as_str(syntax);
                        let span = machine.name.source_span().span;
                        if name == "build" {
                            build_machines.push(span);
                        }
                        free_machines.push((name.to_owned(), span));
                    }
                }
                Item::Data(data) if data.name.as_str(syntax) == "BuildPlan" => {
                    build_data = true;
                }
                _ => {}
            }
        }
        let float_literal_spans = syntax
            .tables
            .expressions
            .iter_expressions()
            .filter(|(_, node)| matches!(node, syntax_trees::expression::ExpressionNode::Float(_)))
            .map(|(handle, _)| syntax.tables.expressions.source_span(handle).span)
            .collect();
        Some(RetainedParseSummary {
            imports,
            build_machines,
            build_data,
            item_identities,
            float_literal_spans,
            free_machines,
            declares_operator_family,
        })
    }

    pub(crate) fn is_decoded(&self) -> bool {
        self.decoded.get().is_some()
    }

    pub(crate) fn parsed_unit(&self) -> Result<&syntax_trees::ParsedUnit, String> {
        if let Some(unit) = self.decoded.get() {
            return Ok(unit);
        }
        let payload = self
            .encoded_syntax
            .as_ref()
            .ok_or_else(|| "retained parse has neither decoded nor encoded syntax".to_owned())?;
        let unit = super::toolchain_store::decode_syntax_payload(payload, self.source.as_ref())
            .ok_or_else(|| "stored toolchain parse payload failed verification".to_owned())?;
        let _ = self.decoded.set(unit);
        Ok(self.decoded.get().expect("just initialized decoded unit"))
    }

    pub(crate) fn into_parsed_unit(self) -> Result<syntax_trees::ParsedUnit, String> {
        let Self {
            source,
            decoded,
            encoded_syntax,
            ..
        } = self;
        if let Some(unit) = decoded.into_inner() {
            return Ok(unit);
        }
        let payload = encoded_syntax
            .ok_or_else(|| "retained parse has neither decoded nor encoded syntax".to_owned())?;
        super::toolchain_store::decode_syntax_payload(&payload, source.as_ref())
            .ok_or_else(|| "stored toolchain parse payload failed verification".to_owned())
    }

    #[cfg(test)]
    pub(super) fn parsed_unit_mut(&mut self) -> &mut syntax_trees::ParsedUnit {
        self.decoded
            .get_mut()
            .expect("test retained parse has decoded unit")
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn root_item_count(&self) -> usize {
        if let Some(summary) = self.summary.get() {
            summary.item_identities.len()
        } else if let Some(unit) = self.decoded.get() {
            unit.root_items.len()
        } else {
            0
        }
    }

    /// Name spans of free machines in this file, before source coordinates are assigned.
    pub fn free_machines<'a>(
        &'a self,
        name: &'a str,
    ) -> impl Iterator<Item = source_text::Span> + 'a {
        self.free_machine_declarations()
            .filter_map(move |(candidate, span)| (candidate == name).then_some(span))
    }

    /// Free machine names in declaration order, excluding attached and local machines.
    pub fn free_machine_declarations(&self) -> impl Iterator<Item = (&str, source_text::Span)> {
        let retained = self.summary_or_compute().into_iter().flat_map(|summary| {
            summary
                .free_machines
                .iter()
                .map(|(name, span)| (name.as_str(), *span))
        });
        let parsed = if self.summary.get().is_none() {
            self.parsed_unit().ok()
        } else {
            None
        };
        retained.chain(parsed.into_iter().flat_map(|unit| {
            let syntax = &unit.syntax;
            unit.root_items()
                .iter()
                .filter_map(move |item| match syntax.root_item(*item) {
                    Item::Machine(machine) if machine.attached_data.is_none() => {
                        Some((machine.name.as_str(syntax), machine.name.source_span().span))
                    }
                    _ => None,
                })
        }))
    }

    pub fn declares_operator_family(&self) -> bool {
        if let Some(summary) = self.summary_or_compute() {
            summary.declares_operator_family
        } else {
            false
        }
    }
}
