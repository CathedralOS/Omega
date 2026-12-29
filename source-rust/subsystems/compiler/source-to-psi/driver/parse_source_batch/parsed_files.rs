// Holds invocation-local `SourceSyntax` forests, deferred retained parses, canonical file/root ordering, and authored import summaries.

use arena::{Arena, HandleSpan};
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{DependencyScope, SourceOrigin};
use source_text::{SourceId, SourceSpan};
use std::{path::Path, sync::Arc};
use syntax_trees::{SyntaxTrees, item::Item};

// @Volatile: bump when `SourceSyntax`, `SyntaxTrees`, or `ParsedFile` wire layout changes.
const SOURCE_SYNTAX_FORMAT: &[u8] = b"OmegaSourceSyntax6";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DeferredParsedUnit {
    pub(crate) id: SourceId,
    pub(crate) path: Box<Path>,
    pub(crate) source: source_files::SlabStr,
    pub(crate) scope: DependencyScope,
    pub(crate) origin: Option<SourceOrigin>,
    pub(crate) unit: Arc<RetainedSourceParse>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceSyntax {
    pub(crate) trees: Arc<SyntaxTrees>, // Materialized syntax forest shared across stages until mutated via `Arc::make_mut`.
    files: Vec<ParsedFile>, // Admitted file metadata paired with root handles (empty handles while deferred).
    pub(crate) deferred: Vec<DeferredParsedUnit>, // Parsed pages awaiting admission coordinates.
}

impl record_storage::Record for SourceSyntax {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.extend(SOURCE_SYNTAX_FORMAT)?;
        self.trees.as_ref().write(output)?;
        self.files.write(output)?;
        // Deferred files already own the source bytes. Save only their
        // capture positions so writing a checkpoint never parses bodies.
        let mut positions = Vec::with_capacity(self.deferred.len());
        let mut pending = self.deferred.iter().peekable();
        for (position, file) in self.files.iter().enumerate() {
            if pending.next_if(|unit| unit.id == file.id).is_some() {
                positions.push(position);
            }
        }
        if pending.next().is_some() {
            return Err(output.error("missing deferred source in parser checkpoint"));
        }
        positions.write(output)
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
        let positions = Vec::<usize>::read(input)?;
        if !positions.is_sorted_by(|left, right| left < right)
            || positions.last().is_some_and(|&last| last >= files.len())
        {
            return Err(input.error("invalid deferred source positions"));
        }
        let selected = positions
            .iter()
            .map(|&position| {
                let file = &files[position];
                source_files::LoadedSource {
                    source_id: file.id,
                    path: file.path.clone(),
                    source: file.source.clone(),
                    origin: file.origin,
                    scope: file.scope,
                }
            })
            .collect();
        let units = super::SourceInput(selected)
            .into_parsed_units(&mut artifacts::compile_timings::CompileTimings::default())
            .map_err(|_| input.error("invalid deferred source"))?;
        let mut deferred = Vec::with_capacity(positions.len());
        for (position, unit) in positions.into_iter().zip(units) {
            let file = &files[position];
            if !file.items.handles.is_empty()
                || file.items.build_data != unit.build_data
                || !unit
                    .free_machines("build")
                    .eq(file.items.build_machines.iter().copied())
            {
                return Err(input.error("deferred source summary changed"));
            }
            deferred.push(DeferredParsedUnit {
                id: file.id,
                path: file.path.clone(),
                source: file.source.clone(),
                scope: file.scope,
                origin: file.origin,
                unit: Arc::new(unit),
            });
        }
        Ok(Self {
            trees,
            files,
            deferred,
        })
    }
}

/// File and item coordinates issued together by the parser.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedFile {
    id: SourceId,
    path: Box<Path>,
    source: source_files::SlabStr,
    scope: DependencyScope,
    origin: Option<SourceOrigin>,
    items: SourceItems,
}

impl record_storage::Record for ParsedFile {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.id.write(output)?;
            self.path.to_path_buf().write(output)?;
            self.source.write(output)?;
            self.scope.write(output)?;
            self.origin.write(output)?;
            self.items.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            Ok(Self {
                id: SourceId::read(input)?,
                path: std::path::PathBuf::read(input)?.into_boxed_path(),
                source: source_files::SlabStr::read(input)?,
                scope: DependencyScope::read(input)?,
                origin: Option::<SourceOrigin>::read(input)?,
                items: SourceItems::read(input)?,
            })
        })
    }
}

impl SourceSyntax {
    /// Tear down deferred parse units and uniquely-owned syntax tables concurrently.
    pub fn parallel_drop(self) {
        drop(self);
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

    #[cfg(any(test, feature = "test-support"))]
    pub fn into_trees(mut self) -> SyntaxTrees {
        self.materialize_all_deferred(&mut artifacts::compile_timings::CompileTimings::default())
            .expect("test source materializes from its captured bytes");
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
        let summary = ParsedSourceSummary {
            source_id: file.source_id,
            path: file.path.clone(),
            source: file.source.clone(),
            origin: file.origin,
            root_items: SourceItems {
                handles: Vec::new(),
                build_machines: unit.free_machines("build").collect(),
                build_data: unit.build_data,
            },
            imports: unit.imports.to_vec(),
            scope: file.scope,
        };
        self.files.push(ParsedFile {
            id: summary.source_id,
            path: summary.path.clone(),
            source: summary.source.clone(),
            scope: summary.scope,
            origin: summary.origin,
            items: summary.root_items.clone(),
        });
        self.deferred.push(DeferredParsedUnit {
            id: file.source_id,
            path: file.path.clone(),
            source: file.source.clone(),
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
        self.materialize_all_deferred_retained(timings)
    }

    fn materialize_all_deferred_retained(
        &mut self,
        _timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<Vec<(SourceId, Vec<syntax_trees::item::ItemHandle>)>, Vec<Diagnostic>> {
        if self.deferred.is_empty() {
            return Ok(Vec::new());
        }
        let deferred = std::mem::take(&mut self.deferred);
        let trees = Arc::make_mut(&mut self.trees);
        let first_page = u32::try_from(trees.page_count())
            .ok()
            .and_then(|count| count.checked_add(1))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("syntax page identity overflow")
                        .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
                ]
            })?;
        if u32::try_from(deferred.len() - 1)
            .ok()
            .and_then(|last| first_page.checked_add(last))
            .is_none()
        {
            return Err(vec![
                Diagnostic::error("parser exhausted its source-page directory")
                    .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
            ]);
        }
        // Adopt retained standalone `SyntaxTrees` pages via parallel move-or-clone
        // plus `relocate_unit(entry.id, next_gen)` instead of re-lexing and
        // re-parsing raw source bytes.
        use syntax_trees::SyntaxRelocate;
        use worker_budget::prelude::*;
        let relocate_entry = |(offset, entry): (usize, DeferredParsedUnit)| -> Result<
            (SourceId, SyntaxTrees, Vec<syntax_trees::item::ItemHandle>),
            &'static str,
        > {
            let generation = first_page + offset as u32;
            let source_id = entry.id;
            let (mut page, mut root_items) = match Arc::try_unwrap(entry.unit) {
                Ok(owned) => (
                    Arc::unwrap_or_clone(owned.page),
                    owned.root_items.into_vec(),
                ),
                Err(shared) => ((*shared.page).clone(), shared.root_items.to_vec()),
            };
            let relocation = page.relocate_unit(source_id, generation)?;
            root_items.relocate(&relocation);
            Ok((source_id, page, root_items))
        };
        let relocated = if deferred.len() >= 4 && worker_budget::current_workers() > 1 {
            deferred
                .into_par_iter()
                .enumerate()
                .map(relocate_entry)
                .collect::<Result<Vec<_>, _>>()
        } else {
            deferred
                .into_iter()
                .enumerate()
                .map(relocate_entry)
                .collect::<Result<Vec<_>, _>>()
        }
        .map_err(|reason| {
            vec![
                Diagnostic::error(format!("retained syntax page relocation failed: {reason}"))
                    .with_refusal_kind(DriverRefusalKind::RetainedSourceStateInvalid),
            ]
        })?;
        let mut admitted = Vec::with_capacity(relocated.len());
        for (source_id, page, root_items) in relocated {
            trees.adopt_page(page);
            admitted.push((source_id, root_items));
        }
        if !self.files.is_empty() {
            if admitted.len() <= 4 {
                for (source_id, handles) in &admitted {
                    if let Some(file) = self.files.iter_mut().find(|file| file.id == *source_id) {
                        file.items.handles = handles.clone();
                    }
                }
            } else {
                let mut admitted_order: Vec<(usize, usize)> = admitted
                    .iter()
                    .enumerate()
                    .map(|(index, (source_id, _))| (source_id.0, index))
                    .collect();
                if !admitted_order.is_sorted_by_key(|&(id, _)| id) {
                    admitted_order.sort_unstable_by_key(|&(id, _)| id);
                }
                for file in &mut self.files {
                    if let Ok(found) =
                        admitted_order.binary_search_by_key(&file.id.0, |&(id, _)| id)
                    {
                        file.items.handles = admitted[admitted_order[found].1].1.clone();
                    }
                }
            }
        }
        Ok(admitted)
    }

    pub(crate) fn materialize_deferred(
        &mut self,
        files: &crate::source_inputs::SourceMap,
        source_items: &mut [(SourceId, SourceItems)],
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        self.materialize_deferred_retained(files, source_items, timings)
    }

    pub(crate) fn materialize_deferred_declarations_only(
        &mut self,
        files: &crate::source_inputs::SourceMap,
        source_items: &mut [(SourceId, SourceItems)],
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        self.materialize_deferred_retained(files, source_items, timings)
    }

    fn materialize_deferred_retained(
        &mut self,
        files: &crate::source_inputs::SourceMap,
        source_items: &mut [(SourceId, SourceItems)],
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.deferred.is_empty() {
            return Ok(());
        }
        let mut admitted = self.materialize_all_deferred_retained(timings)?;
        if admitted.len() <= 4 {
            for (source_id, handles) in admitted {
                if let Some((_, items)) = source_items.iter_mut().find(|(id, _)| *id == source_id) {
                    items.handles = handles;
                }
            }
        } else {
            if !admitted.is_sorted_by_key(|(id, _)| id.0) {
                admitted.sort_unstable_by_key(|(id, _)| id.0);
            }
            for (source_id, items) in source_items.iter_mut() {
                if let Ok(found) = admitted.binary_search_by_key(&source_id.0, |(id, _)| id.0) {
                    items.handles = std::mem::take(&mut admitted[found].1);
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
                    source: unit.source.clone(),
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
        let mut seen = if self
            .files
            .is_sorted_by(|left, right| left.id.0 < right.id.0)
        {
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
            (file.package_identity.as_ref(), name, file.path.as_ref())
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
        // During header discovery the forest can still be empty. The
        // admitted roots will be ordered when their pages are materialized.
        let roots = &self.trees.roots;
        if roots.items.len() <= 1
            && roots.mathematical_definitions.len() <= 1
            && roots.constant_extent_probes.len() <= 1
        {
            return Ok(());
        }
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

        // Deferred files have no handles. An item no parsed file lists
        // keeps its place after the files' items.
        let mut item_ranks: Vec<((u32, u32), usize)> = sorted
            .iter()
            .enumerate()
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
            unit.unit
                .float_literal_spans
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
    pub qualifiers: Arc<[syntax_trees::item::FileQualifier]>,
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
    pub root: Option<Box<str>>,
    /// The admitted logical filename always uses slash separators.
    pub path: Box<str>,
    pub alias: Box<str>,
}

impl std::fmt::Display for SourceImportTarget {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(root) = &self.root {
            write!(formatter, "{{{root}}}/")?;
        }
        write!(formatter, "{} as {}", self.path, self.alias)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedSourceSummary {
    pub source_id: SourceId,
    pub path: Box<Path>,
    pub source: source_files::SlabStr,
    pub origin: Option<SourceOrigin>,
    pub root_items: SourceItems,
    pub imports: Vec<SourceImport>,
    pub scope: DependencyScope,
}

impl Default for ParsedSourceSummary {
    fn default() -> Self {
        Self {
            source_id: SourceId::default(),
            path: Path::new("").into(),
            source: source_files::SlabStr::empty(),
            origin: None,
            root_items: SourceItems::default(),
            imports: Vec::new(),
            scope: DependencyScope::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParsedSourceBatch {
    pub sources: Arena<ParsedSourceSummary>,
    pub batch: HandleSpan<ParsedSourceSummary>,
}
fn format_import_path(
    syntax: &SyntaxTrees,
    components: arena::HandleSpan<syntax_trees::identifier::Identifier>,
) -> Box<str> {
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
    path.into_boxed_str()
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
                        .map(|name| Box::from(name.as_str(syntax))),
                    path: format_import_path(syntax, import.components),
                    alias: Box::from(import.alias.as_str(syntax)),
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
        source: &source_files::SlabStr,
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
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => {}
            }
        }
        Self {
            source_id,
            path: Box::from(path),
            source: source.clone(),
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

/// Whether `syntax` names a float type or writes a float literal.
pub(crate) fn syntax_uses_floats(syntax: &SyntaxTrees) -> bool {
    names_float_type(syntax)
        || syntax
            .expressions
            .iter_expressions()
            .any(|(_, node)| matches!(node, syntax_trees::expression::ExpressionNode::Float(_)))
}

fn names_float_type(syntax: &SyntaxTrees) -> bool {
    syntax
        .type_references
        .iter_type_references()
        .any(|(_, node)| {
            node.as_named()
                .is_some_and(|name| matches!(name.as_str(syntax), "f32" | "f64"))
        })
}

/// The declarations a Build can name before resolution. A type alias is a
/// schema for queries but cannot itself declare BuildPlan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclarationKind {
    Machine { free: bool },
    Data,
    TypeAlias,
    Provider,
    BoundaryTrait { generic: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeclarationHeader<'source> {
    pub name: &'source str,
    pub span: SourceSpan,
    pub kind: DeclarationKind,
    pub is_public: bool,
}

impl<'source> DeclarationHeader<'source> {
    pub(crate) fn from_item(syntax: &'source SyntaxTrees, item: &'source Item) -> Option<Self> {
        let (name, kind, is_public) = match item {
            Item::Machine(machine) => (
                &machine.name,
                DeclarationKind::Machine {
                    free: machine.attached_data.is_none(),
                },
                machine.is_public,
            ),
            Item::Data(data) => (&data.name, DeclarationKind::Data, data.is_public),
            Item::TypeAlias(alias) => (&alias.name, DeclarationKind::TypeAlias, alias.is_public),
            Item::Conformance(provider) => (
                provider.alias.as_ref()?,
                DeclarationKind::Provider,
                provider.is_public,
            ),
            Item::Trait(definition) if definition.is_boundary => (
                &definition.name,
                DeclarationKind::BoundaryTrait {
                    generic: !definition.type_parameters.is_empty()
                        || !definition.lifetime_parameters.is_empty(),
                },
                definition.is_public,
            ),
            Item::Trait(_)
            | Item::Use(_)
            | Item::Capability(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_) => return None,
        };
        Some(Self {
            name: name.as_str(syntax),
            span: name.source_span(),
            kind,
            is_public,
        })
    }
}

/// Authored names stay in the source slab. Only a generated spelling that
/// differs from the text at its diagnostic span needs separate storage.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FileDeclaration {
    spelling: Option<Box<str>>,
    span: source_text::Span,
    kind: DeclarationKind,
    is_public: bool,
}

impl FileDeclaration {
    fn name<'source>(&'source self, source: &'source str) -> &'source str {
        self.spelling
            .as_deref()
            .unwrap_or_else(|| &source[self.span.start..self.span.end])
    }
}

/// File-local facts and shrunk standalone `SyntaxTrees` page shared by
/// discovery, imports, Build queries, and deferred syntax materialization.
/// Private coordinates (`SourceId(1)`, generation `1`) are rebased onto
/// admitted coordinates via `SyntaxTrees::relocate_unit` on adoption.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedSourceParse {
    source: source_files::SlabStr,
    page: Arc<SyntaxTrees>,
    root_items: Box<[syntax_trees::item::ItemHandle]>,
    pub(super) imports: Box<[SourceImport]>,
    declarations: Box<[FileDeclaration]>,
    float_literal_spans: Box<[source_text::Span]>,
    build_data: bool,
    declares_operator_family: bool,
    uses_floats: bool,
    simple_build_entry: bool,
    #[cfg(feature = "test-support")]
    root_count: usize,
}

// A stored capture is an input, not authority to supply precomputed headers.
// Derive every import and declaration from the captured bytes when reopened.
impl record_storage::Record for RetainedSourceParse {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.extend(b"OmegaDiscovery1")?;
        self.source.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        if input.take(b"OmegaDiscovery1".len())? != b"OmegaDiscovery1" {
            return Err(input.error("unsupported source discovery record"));
        }
        let source = source_files::LoadedSource {
            source: source_files::SlabStr::read(input)?,
            ..Default::default()
        };
        super::SourceInput([source].into_iter().collect())
            .into_parsed_units(&mut artifacts::compile_timings::CompileTimings::default())
            .map_err(|_| input.error("invalid source discovery record"))?
            .pop()
            .ok_or_else(|| input.error("missing source discovery record"))
    }
}

impl RetainedSourceParse {
    pub(super) fn project(page: SyntaxTrees, file: syntax_trees::ParsedSource) -> Self {
        let syntax = &page;
        let mut declarations = Vec::with_capacity(file.root_items.len());
        let mut build_data = false;
        let mut declares_operator_family = false;
        let mut simple_build_entry = syntax.roots.mathematical_definitions.is_empty()
            && syntax.roots.constant_extent_probes.is_empty();
        for &handle in &file.root_items {
            let item = syntax.root_item(handle);
            // Project eligibility while the machine's full syntax is available.
            // The Build prelude still checks the imports and admitted source set.
            match item {
                Item::Machine(machine) => {
                    declares_operator_family |= machine.spelling.is_some();
                    simple_build_entry &= machine.attached_data.is_none()
                        && !machine.bodyless
                        && !machine.boundary
                        && machine.spelling.is_none()
                        && machine.satisfies.is_empty()
                        && machine.type_parameters.is_empty()
                        && machine.conformance_bounds.is_empty();
                }
                Item::Use(_) => continue,
                Item::Data(_)
                | Item::TypeAlias(_)
                | Item::Trait(_)
                | Item::Conformance(_)
                | Item::Capability(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_) => simple_build_entry = false,
            }
            if let Some(header) = DeclarationHeader::from_item(syntax, item) {
                let span = header.span.span;
                build_data |= header.kind == DeclarationKind::Data && header.name == "BuildPlan";
                let spelling = (file.source.get(span.start..span.end) != Some(header.name))
                    .then(|| Box::from(header.name));
                declarations.push(FileDeclaration {
                    spelling,
                    span,
                    kind: header.kind,
                    is_public: header.is_public,
                });
            }
        }
        let float_literal_spans: Box<[_]> = syntax
            .expressions
            .iter_expressions()
            .filter(|(_, node)| matches!(node, syntax_trees::expression::ExpressionNode::Float(_)))
            .map(|(handle, _)| syntax.expressions.source_span(handle).span)
            .collect();
        let uses_floats = !float_literal_spans.is_empty() || names_float_type(syntax);
        let imports =
            project_imports(&file.root_items, &file.import_root_range, syntax).into_boxed_slice();
        #[cfg(feature = "test-support")]
        let root_count = file.root_items.len();
        Self {
            source: file.source,
            page: Arc::new(page),
            root_items: file.root_items.into_boxed_slice(),
            imports,
            declarations: declarations.into_boxed_slice(),
            float_literal_spans,
            build_data,
            declares_operator_family,
            uses_floats,
            simple_build_entry: simple_build_entry && !uses_floats,
            #[cfg(feature = "test-support")]
            root_count,
        }
    }

    pub(crate) fn declarations(
        &self,
        source_id: SourceId,
    ) -> impl Iterator<Item = DeclarationHeader<'_>> {
        self.declarations
            .iter()
            .map(move |header| DeclarationHeader {
                name: header.name(&self.source),
                span: SourceSpan::new(source_id, header.span),
                kind: header.kind,
                is_public: header.is_public,
            })
    }

    pub(crate) fn source(&self) -> &source_files::SlabStr {
        &self.source
    }

    pub(crate) fn uses_floats(&self) -> bool {
        self.uses_floats
    }

    pub(crate) fn simple_build_entry(&self) -> bool {
        self.simple_build_entry
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn root_item_count(&self) -> usize {
        self.root_count
    }

    pub fn free_machines<'source>(
        &'source self,
        name: &'source str,
    ) -> impl Iterator<Item = source_text::Span> + 'source {
        self.free_machine_declarations()
            .filter_map(move |(candidate, span)| (candidate == name).then_some(span))
    }

    pub fn free_machine_declarations(&self) -> impl Iterator<Item = (&str, source_text::Span)> {
        self.declarations
            .iter()
            .filter(|header| matches!(header.kind, DeclarationKind::Machine { free: true }))
            .map(|header| (header.name(&self.source), header.span))
    }

    pub fn declares_operator_family(&self) -> bool {
        self.declares_operator_family
    }
}
