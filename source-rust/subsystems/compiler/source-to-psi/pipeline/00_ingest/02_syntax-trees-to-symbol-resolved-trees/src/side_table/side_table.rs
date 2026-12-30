// Drives Stage 02's additive zero-copy resolver over frozen `SyntaxTrees`. We
// move the syntax arena into a `ResolvedSyntaxProgram`, pre-size dense sentinel
// side-tables (`expr_syms`, `type_syms`, `item_syms`, `local_syms`) in O(1)
// from `DenseSyntaxIndex`, and run four sequential steps against a flat
// `SideTableSymbolIndex` (zero `HashMap`/`BTreeMap`):
//   1. `index_imported_interfaces` validates pre-verified `.psi` Section 6
//      interface summaries (non-zero commitments, strictly increasing `decl_id`)
//      and binds them directly under `SymbolId::ROOT` in O(interface size).
//   2. `declarations::index_file_aliases` + `declarations::index_all_declarations`
//      register module scopes, file aliases, nominal declarations, and overload
//      groups.
//   3. `bodies::resolve_all_bodies` (or `resolve_member_dependencies` for a
//      member query) binds all references, statements, and call routes.
//   4. `symbol_index.publish_intrinsics` exports recognized core symbols.
// Every failure records a structured `ResolveRefusal` in
// `side_table.resolve_refusals` so resolution fails closed.

// `resolve_member_types` only walks the transitive type/domain/alias closure of
// the requested `MemberTypes` handles via `ResolveSink::member_types` and never
// resolves executable bodies; `index_product_declarations` stops right after
// Pass 1. Neither partial result may be handed to executable compilation.

// Mirrors the Omega-written Stage 02 resolver at
// `source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve_syntax.omg`.

mod bodies;
mod build_prelude;
pub use build_prelude::BuildPreludeSymbols;
mod declarations;
mod symbols;

use crate::ResolutionRequest;
use symbol_resolved_trees::side_table::{
    CallRoute, ImportedDeclarationKind, ImportedInterfaceSummary, ImportedSymbolBinding,
    ResolveRefusalKind, ResolvedImportedMachine, ResolvedMemberTypes, ResolvedSideTable,
    ResolvedSyntaxProgram, SymbolId,
};
use symbols::SideTableSymbolIndex;
use syntax_trees::DenseSyntaxIndex;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::ItemHandle;
use syntax_trees::statement::StatementHandle;
use syntax_trees::types::TypeReferenceHandle;

/// Incremental wake queue recording newly referenced declaration symbols and
/// member/method names while deferred body resolution is active.
#[derive(Default)]
pub(super) struct DeferredWakeTracker {
    pub(super) symbols: Vec<SymbolId>,
    pub(super) member_names: Vec<u32>,
}

impl DeferredWakeTracker {
    fn compact(&mut self, declarations: usize) {
        // Chunk-local transients cannot wake declarations.
        self.symbols
            .retain(|symbol| symbol.zero_based_index() < declarations);
        self.symbols.sort_unstable_by_key(|symbol| symbol.raw());
        self.symbols.dedup();
        self.member_names.sort_unstable();
        self.member_names.dedup();
    }

    // The wave drain unions these logs into the declaration and member bitsets.
    fn merge(&mut self, chunk: Self) {
        self.symbols.extend(chunk.symbols);
        self.member_names.extend(chunk.member_names);
    }
}

/// Disjoint mutable sink over [`ResolvedSideTable`] paired with a frozen [`DenseSyntaxIndex`],
/// allowing Stage 02 passes to borrow `&SyntaxTrees` directly without cloning AST nodes.
/// Sparse per-chunk dense-slot writes collected during parallel Pass-2 body resolution.
///
/// Small bodies (`<= MAP_THRESHOLD` writes) scan their contiguous L1-hot tail directly
/// with zero hashing or `clear()` overhead. Giant bodies lazily populate `body_expr_map`
/// / `body_type_map` so lookups remain O(1) without O(N^2) scans.
pub(super) struct BodyLocalScope<'a> {
    pub(super) base_side_table: &'a ResolvedSideTable,
    pub(super) expr_writes: Vec<(u32, u32)>,
    pub(super) type_writes: Vec<(u32, u32)>,
    pub(super) local_writes: Vec<(u32, u32)>,
    pub(super) item_writes: Vec<(u32, u32)>,
    body_expr_start: usize,
    body_type_start: usize,
    body_item_start: usize,
    body_expr_map_indexed: usize,
    body_type_map_indexed: usize,
    body_expr_map: arena::FlatFnvMap<u32, u32>,
    body_type_map: arena::FlatFnvMap<u32, u32>,
}
impl<'a> BodyLocalScope<'a> {
    fn new(base_side_table: &'a ResolvedSideTable) -> Self {
        Self {
            base_side_table,
            expr_writes: Vec::new(),
            type_writes: Vec::new(),
            local_writes: Vec::new(),
            item_writes: Vec::new(),
            body_expr_start: 0,
            body_type_start: 0,
            body_item_start: 0,
            body_expr_map_indexed: 0,
            body_type_map_indexed: 0,
            body_expr_map: Default::default(),
            body_type_map: Default::default(),
        }
    }
    pub(super) fn begin_body(&mut self) {
        self.body_expr_start = self.expr_writes.len();
        self.body_type_start = self.type_writes.len();
        self.body_item_start = self.item_writes.len();
        if self.body_expr_map_indexed > 0 {
            self.body_expr_map.clear();
            self.body_expr_map_indexed = 0;
        }
        if self.body_type_map_indexed > 0 {
            self.body_type_map.clear();
            self.body_type_map_indexed = 0;
        }
    }

    #[inline]
    fn lookup_expr(&mut self, slot: u32) -> Option<SymbolId> {
        let body_len = self.expr_writes.len() - self.body_expr_start;
        if body_len <= OVERLAY_MAP_THRESHOLD && self.body_expr_map_indexed == 0 {
            return self.expr_writes[self.body_expr_start..]
                .iter()
                .rev()
                .find(|&&(existing_slot, _)| existing_slot == slot)
                .and_then(|&(_, raw)| SymbolId::new(raw));
        }
        let sync_from = self.body_expr_start + self.body_expr_map_indexed;
        if sync_from < self.expr_writes.len() {
            for &(existing_slot, raw) in &self.expr_writes[sync_from..] {
                self.body_expr_map.insert(existing_slot, raw);
            }
            self.body_expr_map_indexed = body_len;
        }
        self.body_expr_map
            .get(slot)
            .and_then(|&raw| SymbolId::new(raw))
    }

    #[inline]
    fn lookup_type(&mut self, slot: u32) -> Option<SymbolId> {
        let body_len = self.type_writes.len() - self.body_type_start;
        if body_len <= OVERLAY_MAP_THRESHOLD && self.body_type_map_indexed == 0 {
            return self.type_writes[self.body_type_start..]
                .iter()
                .rev()
                .find(|&&(existing_slot, _)| existing_slot == slot)
                .and_then(|&(_, raw)| SymbolId::new(raw));
        }
        let sync_from = self.body_type_start + self.body_type_map_indexed;
        if sync_from < self.type_writes.len() {
            for &(existing_slot, raw) in &self.type_writes[sync_from..] {
                self.body_type_map.insert(existing_slot, raw);
            }
            self.body_type_map_indexed = body_len;
        }
        self.body_type_map
            .get(slot)
            .and_then(|&raw| SymbolId::new(raw))
    }

    #[inline]
    fn lookup_item(&self, slot: u32) -> Option<SymbolId> {
        self.item_writes[self.body_item_start..]
            .iter()
            .rev()
            .find(|&&(existing_slot, _)| existing_slot == slot)
            .and_then(|&(_, raw)| SymbolId::new(raw))
    }
}
const OVERLAY_MAP_THRESHOLD: usize = 32;
pub(super) struct ResolveSink<'a> {
    parallel_overlay: Option<BodyLocalScope<'a>>,
    pub(super) dense_index: &'a DenseSyntaxIndex,
    pub(super) side_table: &'a mut ResolvedSideTable,
    pub(super) member_types: Option<Vec<SymbolId>>, // Worklist populated by `bind_type_symbol` only during `resolve_member_types` queries.
    pub(super) deferred_wakes: Option<DeferredWakeTracker>, // Incremental wake queue populated only when deferred bodies exist.
    pub(super) pending_expressions: Vec<(ExpressionHandle, u16)>, // Shared stack for nested operator chains.
    pub(super) recursion_depth: u16, // Current Rust call-stack depth across expression/type/statement/machine recursion.
    pub(super) current_item: Option<ItemHandle>, // Enclosing declaration item for resolution diagnostics.
}

impl ResolveSink<'_> {
    pub(super) const MAX_RESOLUTION_DEPTH: u16 = 128;
    pub(super) const MAX_ITERATIVE_DEPTH: u16 = 1050;

    #[inline]
    pub(super) fn record_depth_limit(&mut self, span: source_text::SourceSpan) {
        SideTableSymbolIndex::record_refusal(
            self.side_table,
            ResolveRefusalKind::DepthLimit,
            span,
            None,
            None,
        );
    }

    #[inline]
    pub(super) fn enter_depth(&mut self, span: source_text::SourceSpan) -> bool {
        if self.recursion_depth >= Self::MAX_RESOLUTION_DEPTH {
            self.record_depth_limit(span);
            return false;
        }
        self.recursion_depth += 1;
        true
    }

    #[inline]
    pub(super) fn leave_depth(&mut self) {
        self.recursion_depth = self.recursion_depth.saturating_sub(1);
    }
    #[inline]
    pub(super) fn note_deferred_symbol(&mut self, symbol: SymbolId) {
        if let Some(wakes) = &mut self.deferred_wakes {
            wakes.symbols.push(symbol);
        }
    }

    #[inline]
    pub(super) fn note_deferred_member_name(&mut self, name_id: u32) {
        if let Some(wakes) = &mut self.deferred_wakes {
            wakes.member_names.push(name_id);
        }
    }

    #[inline]
    pub(super) fn bind_expression_symbol(
        &mut self,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
        if let Some(wakes) = &mut self.deferred_wakes {
            wakes.symbols.push(symbol);
        }
        if let Some(overlay) = &mut self.parallel_overlay {
            let Some(slot) = self.dense_index.expression_slot(expression) else {
                return false;
            };
            overlay.expr_writes.push((slot, symbol.raw()));
            return true;
        }
        self.side_table
            .bind_expression_symbol(self.dense_index, expression, symbol)
    }

    #[inline]
    pub(super) fn expression_symbol(&mut self, expression: ExpressionHandle) -> Option<SymbolId> {
        if let Some(overlay) = &mut self.parallel_overlay {
            let slot = self.dense_index.expression_slot(expression)?;
            if let Some(symbol) = overlay.lookup_expr(slot) {
                return Some(symbol);
            }
            return overlay
                .base_side_table
                .expression_symbol(self.dense_index, expression);
        }
        self.side_table
            .expression_symbol(self.dense_index, expression)
    }

    #[inline]
    pub(super) fn bind_type_symbol(
        &mut self,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        if let Some(pending) = &mut self.member_types {
            pending.push(symbol);
        }
        if let Some(wakes) = &mut self.deferred_wakes {
            wakes.symbols.push(symbol);
        }
        if let Some(overlay) = &mut self.parallel_overlay {
            let Some(slot) = self.dense_index.type_reference_slot(type_reference) else {
                return false;
            };
            overlay.type_writes.push((slot, symbol.raw()));
            return true;
        }
        self.side_table
            .bind_type_symbol(self.dense_index, type_reference, symbol)
    }

    #[inline]
    pub(super) fn type_symbol(&mut self, type_reference: TypeReferenceHandle) -> Option<SymbolId> {
        if let Some(overlay) = &mut self.parallel_overlay {
            let slot = self.dense_index.type_reference_slot(type_reference)?;
            if let Some(symbol) = overlay.lookup_type(slot) {
                return Some(symbol);
            }
            return overlay
                .base_side_table
                .type_symbol(self.dense_index, type_reference);
        }
        self.side_table
            .type_symbol(self.dense_index, type_reference)
    }

    #[inline]
    pub(super) fn bind_item_symbol(&mut self, item: ItemHandle, symbol: SymbolId) -> bool {
        if let Some(overlay) = &mut self.parallel_overlay {
            let Some(slot) = self.dense_index.items.slot_index(item) else {
                return false;
            };
            overlay.item_writes.push((slot, symbol.raw()));
            return true;
        }
        self.side_table
            .bind_item_symbol(self.dense_index, item, symbol)
    }

    #[inline]
    pub(super) fn read_side_table(&self) -> &ResolvedSideTable {
        match &self.parallel_overlay {
            Some(overlay) => overlay.base_side_table,
            None => self.side_table,
        }
    }

    #[inline]
    pub(super) fn parameter_symbol(&mut self, span: source_text::SourceSpan) -> Option<SymbolId> {
        self.read_side_table()
            .parameter_symbol(span)
            .or_else(|| self.side_table.parameter_symbol(span))
    }

    #[inline]
    pub(super) fn item_symbol(&self, item: ItemHandle) -> Option<SymbolId> {
        if let Some(overlay) = &self.parallel_overlay
            && let Some(slot) = self.dense_index.items.slot_index(item)
            && let Some(symbol) = overlay.lookup_item(slot)
        {
            return Some(symbol);
        }
        self.read_side_table().item_symbol(self.dense_index, item)
    }

    #[inline]
    pub(super) fn bind_local_symbol(
        &mut self,
        statement: StatementHandle,
        symbol: SymbolId,
    ) -> bool {
        if let Some(overlay) = &mut self.parallel_overlay {
            let Some(slot) = self.dense_index.statement_slot(statement) else {
                return false;
            };
            overlay.local_writes.push((slot, symbol.raw()));
            return true;
        }
        self.side_table
            .bind_local_symbol(self.dense_index, statement, symbol)
    }

    #[inline]
    pub(super) fn record_call_route(
        &mut self,
        expression: ExpressionHandle,
        route: CallRoute,
    ) -> bool {
        if let Some(wakes) = &mut self.deferred_wakes
            && let symbol_resolved_trees::side_table::CallRouteKind::ParameterMember(target) =
                route.kind
        {
            wakes.symbols.push(target);
        }
        self.side_table
            .record_call_route(self.dense_index, expression, route)
    }
}

/// Optional upstream interfaces, deferred test-group registrations, and
/// verified bundled stdlib source flags for Stage 02 resolution.
#[derive(Default)]
pub struct ResolutionOptions<'a, 'g> {
    pub imported_interfaces: &'a [ImportedInterfaceSummary],
    pub deferred_test_groups: Option<&'a TestGroups<'g>>,
    /// Per-`SourceId` mask marking bundled stdlib files already verified
    /// against shipped Format 332 stdlib `.psi` artifacts. Bodies of
    /// unreferenced machines and named conformances in these sources stay
    /// deferred across Stages 02â€“04 until woken by live code or Product policy.
    pub deferred_stdlib_sources: Option<&'a [bool]>,
}

/// Paused Stage 02 resolver state returned when verified bundled stdlib bodies
/// stay deferred until Product policy admission (`prepare_product_from_side_tables`)
/// supplies the exact selected entry, export, provider, and native-supply symbols.
pub struct DeferredStdlibResolution {
    symbol_index: SideTableSymbolIndex,
    state: bodies::DeferredBodyState,
}

/// Resolve a [`ResolutionRequest`] directly into a zero-copy [`ResolvedSyntaxProgram`]
/// without cloning or mutating syntax nodes.
///
/// Callers check [`ResolvedSyntaxProgram::is_ok`] and inspect
/// `program.side_table.refusals()` for fail-closed Stage 02 resolution diagnostics.
pub fn resolve_to_side_table(request: ResolutionRequest) -> ResolvedSyntaxProgram {
    resolve_side_table(request, ResolutionOptions::default())
}

/// Resolve a [`ResolutionRequest`] with optional pre-verified upstream Section 6
/// [`ImportedInterfaceSummary`] records and deferred root test groups.
///
/// Fails closed by recording [`ResolveRefusalKind::InvalidImportedInterface`] if any imported
/// summary carries zero cryptographic commitments, empty declaration names, or non-canonical
/// `decl_id` ordering.
pub fn resolve_side_table(
    request: ResolutionRequest,
    options: ResolutionOptions<'_, '_>,
) -> ResolvedSyntaxProgram {
    resolve(
        request,
        options.imported_interfaces,
        None,
        &mut Vec::new(),
        false,
        options.deferred_test_groups,
        options.deferred_stdlib_sources,
        false,
    )
    .0
}

/// Resolve declarations and all live bodies while keeping unreferenced bodies
/// in `options.deferred_stdlib_sources` paused so Product policy admission can
/// supply its exact selected symbols to [`finish_deferred_stdlib_resolution`].
pub fn resolve_side_table_with_deferred_stdlib(
    request: ResolutionRequest,
    options: ResolutionOptions<'_, '_>,
) -> (ResolvedSyntaxProgram, Option<DeferredStdlibResolution>) {
    resolve(
        request,
        options.imported_interfaces,
        None,
        &mut Vec::new(),
        false,
        options.deferred_test_groups,
        options.deferred_stdlib_sources,
        options.deferred_stdlib_sources.is_some(),
    )
}

/// Wake every deferred stdlib body reachable from `pinned_symbols` (such as
/// admitted Product entries, exports, providers, default providers, callbacks,
/// and native supplies), record all remaining unreferenced bodies in
/// `program.side_table.deferred_body_symbols`, and publish transient builtin
/// types.
pub fn finish_deferred_stdlib_resolution(
    program: &mut ResolvedSyntaxProgram,
    deferred: DeferredStdlibResolution,
    pinned_symbols: &[SymbolId],
) {
    let DeferredStdlibResolution {
        mut symbol_index,
        mut state,
    } = deferred;
    let ast = &program.ast;
    let mut sink = ResolveSink {
        parallel_overlay: None,
        dense_index: &program.dense_index,
        side_table: &mut program.side_table,
        member_types: None,
        deferred_wakes: Some(DeferredWakeTracker::default()),
        pending_expressions: Vec::new(),
        recursion_depth: 0,
        current_item: None,
    };
    state.wake_and_finalize(ast, &mut sink, &mut symbol_index, pinned_symbols);
    symbol_index.publish_transient_builtin_types(sink.side_table);
}

/// Build registrations use each author's import scope. Resolve the trait before
/// deciding whether a satisfier can defer checking its body.
pub struct TestGroupRequest<'a> {
    pub author: source_text::SourceId,
    pub path: &'a str,
    pub applied_member: Option<&'a str>,
    pub disabled: bool,
}

#[derive(Default)]
pub struct TestGroups<'a> {
    pub registrations: Vec<TestGroupRequest<'a>>,
    pub selected: Vec<source_text::SourceSpan>,
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
}

fn resolve_test_groups(
    ast: &syntax_trees::SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    files: &crate::source_inputs::SourceMap,
    groups: &TestGroups<'_>,
) -> Vec<ItemHandle> {
    let requirements: Vec<_> = groups
        .registrations
        .iter()
        .filter_map(|group| {
            let path = semantic_vocabulary::SourceLocator::parse(group.path)?;
            let (owner, method) = match group.applied_member {
                Some(method) => (path, method),
                None => path.member()?,
            };
            let name = owner
                .declaration
                .split_once('<')
                .map_or(owner.declaration, |(base, _)| base);
            let target =
                if let Some(alias) = path.alias {
                    let author = files.rejoined_source_id(files.get(group.author)?)?;
                    let mut targets = sink.side_table.product_aliases.iter().filter_map(
                        |(source, key, target)| {
                            (*source == author && key.as_ref() == alias).then_some(*target)
                        },
                    );
                    let target = targets.next()?;
                    if targets.next().is_some() {
                        return None;
                    }
                    Some(target)
                } else {
                    None
                };
            let mut candidates = ast.root_item_handles().iter().filter_map(|&handle| {
                let syntax_trees::item::Item::Trait(definition) = ast.root_item(handle) else {
                    return None;
                };
                let source = definition.name.source_span().source_id;
                let file = files.get(source)?;
                (definition.name.as_str(ast) == name
                    && files.source_is_selected(source)
                    && file.dependency_scope == source_provenance::DependencyScope::Product
                    && target.map_or(file.package_identity == groups.subject, |expected| {
                        expected == source
                    }))
                .then(|| sink.item_symbol(handle))
                .flatten()
            });
            let owner = candidates.next()?;
            candidates
                .next()
                .is_none()
                .then_some((owner, method, group.disabled))
        })
        .collect();
    let mut deferred = Vec::new();
    if requirements.is_empty() {
        return deferred;
    }
    for &handle in ast.root_item_handles() {
        let Some(machine) = ast.root_item(handle).as_machine() else {
            continue;
        };
        if machine.bodyless || machine.attached_data.is_some() || machine.satisfies.is_empty() {
            continue;
        }
        let Some(scope) = sink.item_symbol(handle) else {
            continue;
        };
        for clause in ast.items.satisfies_clauses(machine.satisfies) {
            let Some(member) = &clause.requirement else {
                continue;
            };
            let symbols::QualifiedNameLookup::Resolved { symbol, .. } = symbols.resolve_path_str(
                sink.side_table,
                scope,
                machine.name.source_span().source_id,
                clause.trait_name.as_str(ast),
                symbols::NS_TYPE,
            ) else {
                continue;
            };
            if let Some(&(_, _, disabled)) = requirements
                .iter()
                .find(|&&(owner, method, _)| owner == symbol && member.as_str(ast) == method)
            {
                sink.side_table.registered_test_machines.push(scope);
                if disabled && !groups.selected.contains(&machine.name.source_span()) {
                    deferred.push(handle);
                }
                break;
            }
        }
    }
    deferred
}

/// A selected Product header and the types a declaration description observes.
pub struct MemberTypes {
    pub owner: ItemHandle,
    pub references: Vec<(TypeReferenceHandle, source_text::SourceSpan)>,
}

/// Reusable declaration-indexed base for repeated member-type queries over
/// one assembled syntax forest without re-indexing declarations on each query.
pub struct MemberQueryBase {
    ast: syntax_trees::SyntaxTrees,
    dense_index: DenseSyntaxIndex,
    base_side_table: ResolvedSideTable,
    base_symbol_index: SideTableSymbolIndex,
}

impl MemberQueryBase {
    pub fn syntax(&self) -> &syntax_trees::SyntaxTrees {
        &self.ast
    }

    pub fn restore(&mut self, ast: syntax_trees::SyntaxTrees, dense_index: DenseSyntaxIndex) {
        self.ast = ast;
        self.dense_index = dense_index;
    }
}

/// Build the declaration-indexed base once so repeated member queries over the
/// same assembled Product mount only resolve each member's type dependencies.
pub fn prepare_member_query_base(request: ResolutionRequest) -> MemberQueryBase {
    let ResolutionRequest {
        syntax,
        sources,
        top_level_bindings,
    } = request;

    let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
    let mut symbol_index =
        SideTableSymbolIndex::with_table_counts(program.dense_index.table_counts());
    {
        let ast = &program.ast;
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            member_types: Some(Vec::new()),
            deferred_wakes: None,
            pending_expressions: Vec::new(),
            recursion_depth: 0,
            current_item: None,
        };
        declarations::index_file_aliases(
            ast,
            &mut sink,
            &mut symbol_index,
            sources.as_deref(),
            &top_level_bindings,
        );
        declarations::index_all_declarations(ast, &mut sink, &mut symbol_index, sources.as_deref());
        sink.side_table
            .rebuild_symbol_root_items(ast, sink.dense_index);
    }
    MemberQueryBase {
        ast: program.ast,
        dense_index: program.dense_index,
        base_side_table: program.side_table,
        base_symbol_index: symbol_index,
    }
}

/// Resolve one member's declaration types and dependencies by borrowing the
/// pre-indexed base and temporarily moving `ast` + `dense_index` without cloning.
/// Caller must return `(ast, dense_index)` via [`MemberQueryBase::restore`].
pub fn resolve_member_types_with_base(
    base: &mut MemberQueryBase,
    member: &MemberTypes,
) -> ResolvedMemberTypes {
    let ast = std::mem::take(&mut base.ast);
    let dense_index = std::mem::take(&mut base.dense_index);
    let mut side_table = base.base_side_table.clone();
    let mut symbol_index = base.base_symbol_index.clone();
    let mut declarations = Vec::new();
    {
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &dense_index,
            side_table: &mut side_table,
            member_types: Some(Vec::new()),
            deferred_wakes: None,
            pending_expressions: Vec::new(),
            recursion_depth: 0,
            current_item: None,
        };
        if let Some(scope) = sink.item_symbol(member.owner) {
            if !member.references.is_empty() {
                resolve_member_dependencies(
                    &ast,
                    &mut sink,
                    &mut symbol_index,
                    scope,
                    &member.references,
                    &mut declarations,
                );
            }
        } else {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                symbol_resolved_trees::side_table::ResolveRefusalKind::InvalidHandle,
                member
                    .references
                    .first()
                    .map(|reference| reference.1)
                    .unwrap_or_default(),
                None,
                None,
            );
        }
        symbol_index.publish_intrinsics(sink.side_table);
    }
    ResolvedMemberTypes {
        program: ResolvedSyntaxProgram {
            ast,
            dense_index,
            side_table,
        },
        declarations,
    }
}

/// Only resolve the requested member's declaration types and dependencies.
/// This result cannot replace resolution of executable bodies.
pub fn resolve_member_types(
    request: ResolutionRequest,
    member: &MemberTypes,
) -> ResolvedMemberTypes {
    let mut declarations = Vec::new();
    let program = resolve(
        request,
        &[],
        Some(member),
        &mut declarations,
        false,
        None,
        None,
        false,
    )
    .0;
    ResolvedMemberTypes {
        program,
        declarations,
    }
}

pub fn index_product_declarations(request: ResolutionRequest) -> ResolvedSyntaxProgram {
    resolve(request, &[], None, &mut Vec::new(), true, None, None, false).0
}

fn index_imported_interfaces(
    imported_interfaces: &[ImportedInterfaceSummary],
    sink: &mut ResolveSink<'_>,
    symbol_index: &mut SideTableSymbolIndex,
) {
    if imported_interfaces.is_empty() {
        return;
    }
    let total_decls: usize = imported_interfaces
        .iter()
        .map(|interface| interface.declarations.len())
        .sum();
    let total_machines: usize = imported_interfaces
        .iter()
        .map(|interface| interface.machines.len())
        .sum();
    sink.side_table
        .imported_interfaces
        .reserve(imported_interfaces.len());
    sink.side_table
        .imported_symbol_bindings
        .reserve(total_decls);
    sink.side_table
        .imported_machine_summaries
        .reserve(total_machines);

    for (raw_index, interface) in imported_interfaces.iter().enumerate() {
        let Ok(interface_index) = u32::try_from(raw_index) else {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidImportedInterface,
                source_text::SourceSpan::default(),
                None,
                None,
            );
            return;
        };
        if interface.program_fingerprint == [0u8; 32]
            || interface.abi_hash == [0u8; 32]
            || interface.content_sha256 == [0u8; 32]
        {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidImportedInterface,
                source_text::SourceSpan::default(),
                None,
                None,
            );
            continue;
        }
        let mut previous_machine_decl_id = 0u64;
        let mut machines_canonical = true;
        for machine in &interface.machines {
            if machine.decl_id == 0
                || machine.decl_id <= previous_machine_decl_id
                || machine.content_sha256 == [0u8; 32]
            {
                machines_canonical = false;
                break;
            }
            previous_machine_decl_id = machine.decl_id;
        }
        if !machines_canonical {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidImportedInterface,
                source_text::SourceSpan::default(),
                None,
                None,
            );
            continue;
        }

        let mut previous_decl_id = 0u64;
        let mut decls_canonical = true;
        for declaration in &interface.declarations {
            if declaration.decl_id == 0
                || declaration.decl_id <= previous_decl_id
                || declaration.name.is_empty()
            {
                decls_canonical = false;
                break;
            }
            previous_decl_id = declaration.decl_id;
        }
        if !decls_canonical {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidImportedInterface,
                source_text::SourceSpan::default(),
                None,
                None,
            );
            continue;
        }

        sink.side_table.imported_interfaces.push(interface.clone());
        let mut bound_machines = vec![false; interface.machines.len()];
        for declaration in &interface.declarations {
            let symbol_kind = match declaration.kind {
                ImportedDeclarationKind::Data => symbols::SideTableSymbolKind::Data,
                ImportedDeclarationKind::Machine => symbols::SideTableSymbolKind::Machine,
                ImportedDeclarationKind::Trait => symbols::SideTableSymbolKind::Trait,
                ImportedDeclarationKind::Conformance => symbols::SideTableSymbolKind::Conformance,
                ImportedDeclarationKind::Domain => symbols::SideTableSymbolKind::Domain,
                ImportedDeclarationKind::Const => symbols::SideTableSymbolKind::Constant,
                ImportedDeclarationKind::Proposition => symbols::SideTableSymbolKind::Proposition,
            };
            let name_id = symbol_index.intern_str(&declaration.name);
            let symbol = symbol_index.insert_symbol(
                symbol_kind,
                Some(SymbolId::ROOT),
                name_id,
                source_text::SourceId(0),
                true,
                None,
            );
            sink.side_table
                .imported_symbol_bindings
                .push(ImportedSymbolBinding {
                    symbol,
                    interface_index,
                    decl_id: declaration.decl_id,
                    kind: declaration.kind,
                    abi_hash: declaration.abi_hash,
                });
            if declaration.kind == ImportedDeclarationKind::Machine
                && let Ok(machine_slot) = interface
                    .machines
                    .binary_search_by_key(&declaration.decl_id, |summary| summary.decl_id)
            {
                bound_machines[machine_slot] = true;
                sink.side_table
                    .imported_machine_summaries
                    .push(ResolvedImportedMachine {
                        symbol,
                        interface_index,
                        summary: interface.machines[machine_slot],
                    });
            }
        }
        // Preserve any remaining machine summaries whose numeric MachineId overlapped a Data
        // type_id in `public_decls` so every 64-byte MachineSummary remains addressable.
        for (machine_slot, machine_summary) in interface.machines.iter().enumerate() {
            if bound_machines[machine_slot] {
                continue;
            }
            let symbol = symbol_index.insert_symbol(
                symbols::SideTableSymbolKind::Machine,
                Some(SymbolId::ROOT),
                0,
                source_text::SourceId(0),
                true,
                None,
            );
            sink.side_table
                .imported_machine_summaries
                .push(ResolvedImportedMachine {
                    symbol,
                    interface_index,
                    summary: *machine_summary,
                });
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve(
    request: ResolutionRequest,
    imported_interfaces: &[ImportedInterfaceSummary],
    member: Option<&MemberTypes>,
    declarations: &mut Vec<ItemHandle>,
    index_only: bool,
    groups: Option<&TestGroups<'_>>,
    deferred_stdlib_sources: Option<&[bool]>,
    pause_deferred_stdlib: bool,
) -> (ResolvedSyntaxProgram, Option<DeferredStdlibResolution>) {
    let ResolutionRequest {
        syntax,
        sources,
        top_level_bindings,
    } = request;

    let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
    let mut symbol_index =
        SideTableSymbolIndex::with_table_counts(program.dense_index.table_counts());
    let mut paused_state: Option<bodies::DeferredBodyState> = None;

    {
        let ast = &program.ast;
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            member_types: member.map(|_| Vec::new()),
            deferred_wakes: None,
            pending_expressions: Vec::new(),
            recursion_depth: 0,
            current_item: None,
        };
        index_imported_interfaces(imported_interfaces, &mut sink, &mut symbol_index);
        declarations::index_file_aliases(
            ast,
            &mut sink,
            &mut symbol_index,
            sources.as_deref(),
            &top_level_bindings,
        );
        declarations::index_all_declarations(ast, &mut sink, &mut symbol_index, sources.as_deref());
        sink.side_table
            .rebuild_symbol_root_items(ast, sink.dense_index);
        if index_only {
            // Wait until all files are indexed so forward and imported traits
            // have the same identity as they do during full body resolution.
            for &handle in ast.root_item_handles() {
                if let syntax_trees::item::Item::Domain(domain) = ast.root_item(handle)
                    && domain.target_type.is_valid()
                    && let Some(scope) = sink.item_symbol(handle)
                {
                    bodies::resolve_domain_carrier(
                        ast,
                        &mut sink,
                        &mut symbol_index,
                        scope,
                        domain,
                    );
                }
                if let Some(machine) = ast.root_item(handle).as_machine()
                    && !machine.satisfies.is_empty()
                    && let Some(scope) = sink.item_symbol(handle)
                {
                    bodies::resolve_satisfied_traits(
                        ast,
                        &mut sink,
                        &mut symbol_index,
                        scope,
                        machine,
                    );
                }
            }
            symbol_index.publish_intrinsics(sink.side_table);
            return (program, None);
        }
        if let Some(member) = member {
            if let Some(scope) = sink.item_symbol(member.owner) {
                if !member.references.is_empty() {
                    resolve_member_dependencies(
                        ast,
                        &mut sink,
                        &mut symbol_index,
                        scope,
                        &member.references,
                        declarations,
                    );
                }
            } else {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    symbol_resolved_trees::side_table::ResolveRefusalKind::InvalidHandle,
                    member
                        .references
                        .first()
                        .map(|reference| reference.1)
                        .unwrap_or_default(),
                    None,
                    None,
                );
            }
            symbol_index.publish_intrinsics(sink.side_table);
        } else {
            symbol_index.publish_declaration_intrinsics_from(sink.side_table, 0);
            let deferred = groups
                .zip(sources.as_deref())
                .map(|(groups, files)| {
                    resolve_test_groups(ast, &mut sink, &mut symbol_index, files, groups)
                })
                .unwrap_or_default();
            if pause_deferred_stdlib && deferred_stdlib_sources.is_some() {
                paused_state = bodies::resolve_all_bodies_pausable(
                    ast,
                    &mut sink,
                    &mut symbol_index,
                    &deferred,
                    deferred_stdlib_sources,
                    true,
                );
            } else {
                let _ = bodies::resolve_all_bodies_pausable(
                    ast,
                    &mut sink,
                    &mut symbol_index,
                    &deferred,
                    deferred_stdlib_sources,
                    false,
                );
            }
            if paused_state.is_none() {
                symbol_index.publish_transient_builtin_types(sink.side_table);
            }
        }
    }

    let paused = paused_state.map(|state| DeferredStdlibResolution {
        symbol_index,
        state,
    });
    (program, paused)
}

fn resolve_member_dependencies(
    syntax: &syntax_trees::SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    owner: SymbolId,
    references: &[(TypeReferenceHandle, source_text::SourceSpan)],
    declarations: &mut Vec<ItemHandle>,
) {
    use syntax_trees::item::Item;
    for &(reference, span) in references {
        bodies::resolve_type_reference(syntax, sink, symbols, owner, span.source_id, reference);
    }
    // Follow the symbol actually selected in each declaring file. In particular,
    // a type alias may expand to another file's generic alias and a policy.
    let mut visited = vec![false; sink.dense_index.table_counts().item_count];
    while let Some(symbol) = sink.member_types.as_mut().and_then(Vec::pop) {
        let Some(record) = symbols.record(symbol).copied() else {
            continue;
        };
        let Some(item) = symbols.item_handle(symbol) else {
            continue;
        };
        let Some(index) = sink.dense_index.item_index(item) else {
            continue;
        };
        if std::mem::replace(&mut visited[index], true) {
            continue;
        }
        declarations.push(item);
        let parameters = match syntax.items.item(item) {
            Item::Data(data) => data.type_parameters,
            Item::Domain(domain) => {
                bodies::resolve_type_reference(
                    syntax,
                    sink,
                    symbols,
                    symbol,
                    record.source_id(),
                    domain.target_type,
                );
                domain.type_parameters
            }
            Item::TypeAlias(alias) => {
                for reference in [alias.authored_expansion, alias.expansion] {
                    if reference.is_valid() {
                        bodies::resolve_type_reference(
                            syntax,
                            sink,
                            symbols,
                            symbol,
                            record.source_id(),
                            reference,
                        );
                    }
                }
                alias.type_parameters
            }
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Machine(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Trait(_)
            | Item::Use(_) => continue,
        };
        bodies::resolve_type_parameter_types(
            syntax,
            sink,
            symbols,
            symbol,
            record.source_id(),
            parameters,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::resolve_to_side_table;
    use crate::ResolutionRequest;
    use arena::HandleSpan;
    use source_text::{SourceId, SourceSpan, Span};
    use symbol_resolved_trees::side_table::ResolveRefusalKind;
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{Item, Machine, State, TraitDefinition};
    use syntax_trees::types::TypeReferenceNode;

    fn make_ident(text: &str, source_id: SourceId) -> Identifier {
        let span = SourceSpan::new(source_id, Span::new(0, text.len()));
        Identifier::new(text, span)
    }

    #[test]
    fn constrained_reference_preserves_imported_domain_ordinals_and_respects_visibility() {
        use crate::source_symbols::SourceScopedTopLevelBinding;
        use syntax_trees::item::{ConstSyntax, DomainDefinition};
        use syntax_trees::types::DomainConstraint;

        for visible in [true, false] {
            let caller = SourceId(1);
            let policies = SourceId(2);
            let mut syntax = SyntaxTrees::new(caller);
            let mut domain = |member: &str, is_public: bool| {
                let target_type = syntax
                    .type_references
                    .insert_named(make_ident("u64", policies));
                syntax.push_root_item(Item::Domain(DomainDefinition {
                    name: make_ident(&format!("u64::{member}"), policies),
                    qualified_member: Some(std::sync::Arc::new(make_ident(member, policies))),
                    target_type,
                    is_public,
                    ..Default::default()
                }))
            };
            let provenance = domain("Provenance", true);
            let permitted = domain("Permitted", visible);

            let base = syntax
                .type_references
                .insert_named(make_ident("u64", caller));
            let constraints = syntax.type_references.insert_constraints(
                ["|rules|::Permitted", "|rules|::Provenance"].map(|name| DomainConstraint {
                    name: make_ident(name, caller),
                    ..Default::default()
                }),
            );
            let qualified = syntax.type_references.insert_constrained(base, constraints);
            let reference = syntax
                .type_references
                .insert_reference(qualified, language_core::ReferenceAccess::Shared);
            let owner = syntax.push_root_item(Item::Const(
                ConstSyntax {
                    name: make_ident("table", caller),
                    type_reference: reference,
                    ..Default::default()
                }
                .into(),
            ));

            let program = super::resolve_member_types(
                ResolutionRequest {
                    syntax,
                    sources: None,
                    top_level_bindings: vec![SourceScopedTopLevelBinding::file_import(
                        caller, policies, "rules",
                    )],
                },
                &super::MemberTypes {
                    owner,
                    references: vec![(reference, make_ident("table", caller).source_span())],
                },
            )
            .program;
            if visible {
                assert!(program.is_ok(), "{:?}", program.side_table.refusals());
            } else {
                assert!(
                    program
                        .side_table
                        .refusals()
                        .iter()
                        .any(|refusal| { refusal.kind == ResolveRefusalKind::UndeclaredType })
                );
            }
            assert!(program.type_symbol(base).is_some());
            assert_eq!(program.type_symbol(qualified), None);
            let selected = |ordinal| {
                program
                    .side_table
                    .constraint_domain(&program.dense_index, qualified, ordinal)
            };
            let first = program.item_symbol(permitted).unwrap();
            let second = program.item_symbol(provenance).unwrap();
            assert_ne!(first, second);
            assert_eq!(selected(0), visible.then_some(first));
            assert_eq!(selected(1), Some(second));
            assert_eq!(selected(2), None);
        }
    }

    fn empty_trait(name: Identifier, is_public: bool, is_boundary: bool) -> TraitDefinition {
        TraitDefinition {
            is_boundary,
            is_public,
            name,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::empty(),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }
    }

    #[test]
    fn bare_conformance_trait_requires_a_local_declaration() {
        let owner = SourceId(1);
        let resolve = |declaration| {
            let mut syntax = SyntaxTrees::new(owner);
            syntax.push_root_item(Item::Trait(empty_trait(
                make_ident("Readable", declaration),
                true,
                false,
            )));
            syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                alias: Some(make_ident("Reader", owner)),
                trait_name: make_ident("Readable", owner),
                ..Default::default()
            }));
            resolve_to_side_table(ResolutionRequest::new(syntax))
        };
        assert!(resolve(owner).is_ok());
        let sibling = resolve(SourceId(2));
        assert!(
            sibling.resolution_diagnostics().iter().any(|diagnostic| {
                diagnostic.message.contains("unknown trait `Readable`")
                    && diagnostic.source_span == Some(make_ident("Readable", owner).source_span())
            }),
            "{:?}",
            sibling.resolution_diagnostics()
        );
    }

    #[test]
    fn service_reach_resolves_transitively_loaded_public_trait_and_refuses_unknown_or_private() {
        let app_source = SourceId(2);
        let run_case = |reach_name: &str, trait_is_public: bool| {
            let auth_source = SourceId(1);
            let mut syntax = SyntaxTrees::new(app_source);

            syntax.push_root_item(Item::Trait(empty_trait(
                make_ident("ClockObservation", auth_source),
                trait_is_public,
                true,
            )));

            let reach_ident = make_ident(reach_name, app_source);
            let reach_ref = syntax
                .type_references
                .insert(TypeReferenceNode::Named(reach_ident));
            let reach_slot = syntax
                .type_references
                .append_type_reference_handle(reach_ref);
            let reach_span = HandleSpan::from_parts(reach_slot, 1);

            let state_name = make_ident("run_main", app_source);
            let state = syntax.items.insert_state(&State {
                name: state_name.clone(),
                ..Default::default()
            });
            let state_slot = syntax.items.append_state_handle(state);
            let states = HandleSpan::from_parts(state_slot, 1);
            syntax.push_root_item(Item::Machine(Machine {
                name: state_name,
                service_reaches: reach_span,
                states,
                ..Default::default()
            }));

            resolve_to_side_table(ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
            })
        };

        // Positive: bare `reaches ClockObservation` resolves against a public boundary trait
        // loaded in another source module without requiring a direct file alias.
        let pos = run_case("ClockObservation", true);
        assert!(
            pos.is_ok(),
            "transitively loaded public authority trait must resolve in reaches: {:?}",
            pos.side_table.refusals()
        );

        // Negative twin 1: unknown authority name must fail closed with UndeclaredType.
        let neg_unknown = run_case("UnknownAuthority", true);
        let errors = neg_unknown.resolution_diagnostics();
        assert_eq!(
            errors[0].message,
            "this type name has no visible declaration in its source scope, and an unknown type name is an error wherever it appears: `UnknownAuthority` while reading the signature of `run_main`"
        );
        assert_eq!(
            errors[0].source_span,
            Some(make_ident("UnknownAuthority", app_source).source_span())
        );
        assert!(
            neg_unknown
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredType),
            "unknown authority in reaches must be refused with UndeclaredType"
        );

        // Negative twin 2: non-public trait in another module must NOT resolve transitively.
        let neg_private = run_case("ClockObservation", false);
        assert!(
            neg_private
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredType),
            "private trait in another module must fail closed with UndeclaredType in reaches"
        );
    }

    #[test]
    fn alias_qualified_trait_machine_requirement_resolves_in_const_param_and_refuses_unknown() {
        use crate::source_symbols::SourceScopedTopLevelBinding;
        use syntax_trees::item::{StateSignature, TypeParameter, TypeParameterKind};

        let run_case = |param_type_path: &str| {
            let thread_source = SourceId(1);
            let pool_source = SourceId(2);
            let mut syntax = SyntaxTrees::new(pool_source);

            let signature = syntax.items.insert_state_signature(&StateSignature {
                name: make_ident("spawn_worker", thread_source),
                ..Default::default()
            });
            let signature_slot = syntax.items.append_state_signature_handle(signature);
            let trait_machines = HandleSpan::from_parts(signature_slot, 1);
            syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("WorkerPoolSpawner", thread_source),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: trait_machines,
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

            let type_ref = syntax
                .type_references
                .insert(TypeReferenceNode::Named(make_ident(
                    param_type_path,
                    pool_source,
                )));
            let parameter_slot = syntax.items.append_type_parameter(TypeParameter {
                name: make_ident("Spawn", pool_source),
                kind: TypeParameterKind::Const {
                    type_reference: type_ref,
                },
                ..Default::default()
            });
            let type_parameters = HandleSpan::from_parts(parameter_slot, 1);
            let state_name = make_ident("start_worker_group", pool_source);
            let state = syntax.items.insert_state(&State {
                name: state_name.clone(),
                ..Default::default()
            });
            let state_slot = syntax.items.append_state_handle(state);
            syntax.push_root_item(Item::Machine(Machine {
                name: state_name,
                type_parameters,
                states: HandleSpan::from_parts(state_slot, 1),
                ..Default::default()
            }));

            resolve_to_side_table(ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: vec![SourceScopedTopLevelBinding::file_import(
                    pool_source,
                    thread_source,
                    "thread",
                )],
            })
        };

        let positive = run_case("|thread|::WorkerPoolSpawner::spawn_worker");
        assert!(
            positive.is_ok(),
            "alias-qualified trait machine requirement must resolve in const param contract: {:?}",
            positive.side_table.refusals()
        );

        let negative = run_case("|thread|::WorkerPoolSpawner::missing_worker");
        assert!(
            negative
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredType),
            "unknown member on alias-qualified trait must fail closed with UndeclaredType"
        );
    }

    #[test]
    fn boundary_trait_signature_invokes_resolves_declared_service_and_refuses_unknown() {
        use syntax_trees::item::StateSignature;

        let run_case = |invoked_name: &str| {
            let source = SourceId(1);
            let mut syntax = SyntaxTrees::new(source);

            let leaf_item = syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("SelectedBodyCheck", source),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::empty(),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

            let invoke_ref = syntax
                .type_references
                .insert(TypeReferenceNode::Named(make_ident(invoked_name, source)));
            let invoke_slot = syntax
                .type_references
                .append_type_reference_handle(invoke_ref);
            let signature = syntax.items.insert_state_signature(&StateSignature {
                name: make_ident("observe_target", source),
                invokes: HandleSpan::from_parts(invoke_slot, 1),
                ..Default::default()
            });
            let signature_slot = syntax.items.append_state_signature_handle(signature);
            syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("SelectedObserveTarget", source),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::from_parts(signature_slot, 1),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

            let resolved = resolve_to_side_table(ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
            });
            (resolved, leaf_item, invoke_ref)
        };

        let (positive, leaf_item, invoke_ref) = run_case("SelectedBodyCheck");
        assert!(
            positive.is_ok(),
            "declared boundary trait in StateSignature::invokes must resolve: {:?}",
            positive.side_table.refusals()
        );
        let leaf_symbol = positive
            .side_table
            .item_symbol(&positive.dense_index, leaf_item)
            .expect("leaf boundary trait must have a SymbolId");
        assert_eq!(
            positive
                .side_table
                .type_symbol(&positive.dense_index, invoke_ref),
            Some(leaf_symbol),
            "StateSignature::invokes reference must bind to the declared boundary trait symbol"
        );

        let (negative, _, _) = run_case("UndeclaredService");
        assert!(
            negative
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredIdentifier),
            "unknown service in StateSignature::invokes must fail closed with UndeclaredIdentifier"
        );
    }

    #[test]
    fn deferred_body_items_distinguish_multi_file_handle_generations() {
        use super::{
            ResolveSink, ResolvedSyntaxProgram, SideTableSymbolIndex, bodies, declarations,
        };
        use syntax_trees::item::{DataDefinition, DataField, DataMember};

        let empty_data = |name, members| DataDefinition {
            access_policy: None,
            name,
            is_public: true,
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            properties: Default::default(),
            quotient: None,
            requires_facts: HandleSpan::empty(),
            members,
        };

        let file_a_source = SourceId(1);
        let mut syntax = SyntaxTrees::new_with_generation(file_a_source, 1);
        let region_item = syntax.push_root_item(Item::Data(empty_data(
            make_ident("CodeRegion", file_a_source),
            HandleSpan::empty(),
        )));
        let region_ref = syntax
            .type_references
            .insert(TypeReferenceNode::Named(make_ident(
                "CodeRegion",
                file_a_source,
            )));
        let field_slot = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: make_ident("region", file_a_source),
                type_reference: region_ref,
                ..Default::default()
            }));
        let layout_item = syntax.push_root_item(Item::Data(empty_data(
            make_ident("CodeLayout", file_a_source),
            HandleSpan::from_parts(field_slot, 1),
        )));

        let file_b_source = SourceId(2);
        let mut other = SyntaxTrees::new_with_generation(file_b_source, 2);
        other.push_root_item(Item::Trait(empty_trait(
            make_ident("Checks", file_b_source),
            true,
            false,
        )));
        let state_name = make_ident("would_crash", file_b_source);
        let state = other.items.insert_state(&State {
            name: state_name.clone(),
            ..Default::default()
        });
        let state_slot = other.items.append_state_handle(state);
        other.push_root_item(Item::Machine(Machine {
            name: state_name,
            states: HandleSpan::from_parts(state_slot, 1),
            ..Default::default()
        }));

        syntax.adopt_page(other);
        let deferred_machine_item = *syntax
            .root_item_handles()
            .last()
            .expect("merged syntax must include deferred machine item");
        assert_eq!(
            layout_item.arena_index(),
            deferred_machine_item.arena_index(),
            "regression precondition: distinct merged files must produce colliding arena_index"
        );
        assert_ne!(
            layout_item.generation(),
            deferred_machine_item.generation(),
            "regression precondition: merged files must differ in handle generation"
        );

        let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
        let mut symbol_index =
            SideTableSymbolIndex::with_table_counts(program.dense_index.table_counts());
        {
            let ast = &program.ast;
            let mut sink = ResolveSink {
                parallel_overlay: None,
                dense_index: &program.dense_index,
                side_table: &mut program.side_table,
                member_types: None,
                deferred_wakes: None,
                pending_expressions: Vec::new(),
                recursion_depth: 0,
                current_item: None,
            };
            declarations::index_all_declarations(ast, &mut sink, &mut symbol_index, None);
            bodies::resolve_all_bodies(ast, &mut sink, &mut symbol_index, &[deferred_machine_item]);
            symbol_index.publish_intrinsics(sink.side_table);
        }

        assert!(
            program.is_ok(),
            "resolving with a deferred machine must succeed: {:?}",
            program.side_table.refusals()
        );
        let region_symbol = program
            .item_symbol(region_item)
            .expect("CodeRegion must have a symbol");
        let deferred_machine_symbol = program
            .item_symbol(deferred_machine_item)
            .expect("would_crash must have a symbol");
        assert_eq!(
            program.type_symbol(region_ref),
            Some(region_symbol),
            "non-deferred item sharing arena_index with a deferred item must still resolve its field types"
        );
        assert_eq!(
            program.side_table.deferred_body_symbols,
            vec![deferred_machine_symbol],
            "only the deferred machine handle in its own generation may be marked deferred"
        );
    }

    #[test]
    fn deferred_bodies_wake_transitively_and_leave_unreferenced_errors_deferred() {
        use super::{
            ResolveSink, ResolvedSyntaxProgram, SideTableSymbolIndex, bodies, declarations,
        };
        let source = "machine root() -> u64 { first() }
                      machine first() -> u64 { second() }
                      machine second() -> u64 { unknown }
                      machine unused() -> u64 { also_unknown }";
        let mut scratch = tokens::TokenScratch::default();
        let tokens = source_lexer::lex_unit_reusing(source, &mut scratch).unwrap();
        let source_id = SourceId(1);
        let mut syntax = SyntaxTrees::new(source_id);
        source_parser::parse_into(&mut syntax, source_id, &tokens).unwrap();
        let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
        let mut symbols =
            SideTableSymbolIndex::with_table_counts(program.dense_index.table_counts());
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            member_types: None,
            deferred_wakes: None,
            pending_expressions: Vec::new(),
            recursion_depth: 0,
            current_item: None,
        };
        let ast = &program.ast;
        declarations::index_all_declarations(ast, &mut sink, &mut symbols, None);
        let deferred = &ast.root_item_handles()[1..];
        bodies::resolve_all_bodies(ast, &mut sink, &mut symbols, deferred);
        assert_eq!(
            sink.side_table.deferred_body_symbols,
            [sink.item_symbol(deferred[2]).unwrap()]
        );
        let refusals = sink.side_table.refusals();
        assert_eq!(refusals.len(), 1);
        assert_eq!(refusals[0].kind, ResolveRefusalKind::UndeclaredIdentifier);
    }

    #[test]
    fn deferred_stdlib_defers_unreferenced_bodies_and_wakes_pinned_targets() {
        use super::{
            ResolutionOptions, ResolutionRequest, SymbolId, finish_deferred_stdlib_resolution,
            resolve_side_table_with_deferred_stdlib,
        };
        use crate::source_symbols::SourceScopedTopLevelBinding;

        let stdlib_source = "
            public data Boxed { value: u64; }
            public trait Service { machine run() -> u64; }
            public machine used_helper() -> u64 { transitive_helper() }
            machine transitive_helper() -> u64 { 1 }
            machine unused_helper() -> u64 {
                missing_unused
                machine nested_dead() -> u64 { missing_nested }
            }
            machine pinned_selected() -> u64 { 7 }
            machine unused_selected() -> u64 { missing_selected }
            public PinnedProvider satisfies Service {
                Service::run = pinned_selected;
            }
            public UnusedProvider satisfies Service {
                machine run() -> u64 { missing_provider_body }
            }
            public UnusedSelectedProvider satisfies Service {
                Service::run = unused_selected;
            }
        ";
        let user_source = "
            machine entry(b: |std|::Boxed) -> u64 {
                let x: u64 = b.value;
                |std|::used_helper() + x
            }
        ";
        let mut scratch = tokens::TokenScratch::default();
        let stdlib_tokens = source_lexer::lex_unit_reusing(stdlib_source, &mut scratch).unwrap();
        let user_tokens = source_lexer::lex_unit_reusing(user_source, &mut scratch).unwrap();

        let stdlib_id = SourceId(1);
        let user_id = SourceId(2);
        let mut syntax = SyntaxTrees::new(stdlib_id);
        source_parser::parse_into(&mut syntax, stdlib_id, &stdlib_tokens).unwrap();
        source_parser::parse_into(&mut syntax, user_id, &user_tokens).unwrap();

        let stdlib_mask = [false, true, false];
        let (mut program, deferred) = resolve_side_table_with_deferred_stdlib(
            ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: vec![SourceScopedTopLevelBinding::file_import(
                    user_id, stdlib_id, "std",
                )],
            },
            ResolutionOptions {
                imported_interfaces: &[],
                deferred_test_groups: None,
                deferred_stdlib_sources: Some(&stdlib_mask),
            },
        );
        let deferred = deferred.expect("unreferenced stdlib items should pause resolution");
        assert!(
            program.is_ok(),
            "live user and transitive stdlib items must resolve cleanly: {:?}",
            program.side_table.refusals()
        );

        let find_item_symbol = |name: &str| -> SymbolId {
            for &handle in program.ast.root_item_handles() {
                match program.ast.root_item(handle) {
                    syntax_trees::item::Item::Machine(machine)
                        if machine.name.as_str(&program.ast) == name =>
                    {
                        return program.item_symbol(handle).unwrap();
                    }
                    syntax_trees::item::Item::Conformance(conformance)
                        if conformance
                            .alias
                            .as_ref()
                            .is_some_and(|alias| alias.as_str(&program.ast) == name) =>
                    {
                        return program.item_symbol(handle).unwrap();
                    }
                    syntax_trees::item::Item::Capability(_)
                    | syntax_trees::item::Item::Conformance(_)
                    | syntax_trees::item::Item::Const(_)
                    | syntax_trees::item::Item::Data(_)
                    | syntax_trees::item::Item::Domain(_)
                    | syntax_trees::item::Item::Machine(_)
                    | syntax_trees::item::Item::Measure(_)
                    | syntax_trees::item::Item::Package(_)
                    | syntax_trees::item::Item::Trait(_)
                    | syntax_trees::item::Item::TypeAlias(_)
                    | syntax_trees::item::Item::Use(_) => {}
                }
            }
            panic!("missing symbol {name}");
        };

        let used_helper = find_item_symbol("used_helper");
        let transitive_helper = find_item_symbol("transitive_helper");
        let unused_helper = find_item_symbol("unused_helper");
        let pinned_selected = find_item_symbol("pinned_selected");
        let unused_selected = find_item_symbol("unused_selected");
        let pinned_provider = find_item_symbol("PinnedProvider");
        let unused_provider = find_item_symbol("UnusedProvider");
        let unused_selected_provider = find_item_symbol("UnusedSelectedProvider");

        finish_deferred_stdlib_resolution(&mut program, deferred, &[pinned_provider]);
        assert!(
            program.is_ok(),
            "pinning PinnedProvider must not wake unreferenced stdlib error bodies: {:?}",
            program.side_table.refusals()
        );

        let deferred_syms = &program.side_table.deferred_body_symbols;
        assert!(!deferred_syms.contains(&used_helper));
        assert!(!deferred_syms.contains(&transitive_helper));
        assert!(!deferred_syms.contains(&pinned_provider));
        assert!(
            !deferred_syms.contains(&pinned_selected),
            "pinning PinnedProvider must wake its Selection target"
        );
        assert!(deferred_syms.contains(&unused_helper));
        assert!(deferred_syms.contains(&unused_selected));
        assert!(deferred_syms.contains(&unused_provider));
        assert!(deferred_syms.contains(&unused_selected_provider));
        let unused_member = program
            .side_table
            .conformance_member_symbol(unused_provider.raw(), 0)
            .expect("UnusedProvider::run member symbol");
        assert!(
            deferred_syms.contains(&unused_member),
            "deferred conformance member must be recorded in deferred_body_symbols"
        );
        let unused_handle = program
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find(|&handle| program.item_symbol(handle) == Some(unused_helper))
            .unwrap();
        let syntax_trees::item::Item::Machine(unused_machine) =
            program.ast.root_item(unused_handle)
        else {
            panic!("expected machine");
        };
        let nested_handle = unused_machine.nested_machines.handles().next().unwrap();
        let nested_symbol = program.item_symbol(nested_handle).unwrap();
        assert!(
            deferred_syms.contains(&nested_symbol),
            "nested machine inside deferred stdlib machine must be recorded in deferred_body_symbols"
        );
    }
}

#[test]
fn parallel_body_determinism_twins() {
    use crate::{ResolutionRequest, resolve_to_side_table, source_inputs::SourceMap};
    use source_text::SourceId;
    use std::fmt::Write;
    use syntax_trees::SyntaxTrees;
    for invalid in [false, true] {
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut files = SourceMap::default();
                    let mut syntax = SyntaxTrees::new(SourceId(0));
                    for (page, (root, file)) in [
                        ("app", "main.omg"),
                        ("app", "helper.omg"),
                        ("other", "helper.omg"),
                    ]
                    .into_iter()
                    .enumerate()
                    {
                        let mut source = if page == 0 {
                            "use helper.omg as helper;\n\
                             trait Step { machine apply(value: u64) -> u64; }\n\
                             machine keep(value: u64) -> u64 { value }\n\
                             Keeper satisfies Step { Step::apply = keep; }"
                                .to_owned()
                        } else {
                            "public machine identity<Value>(value: Value) -> Value { value }"
                                .to_owned()
                        };
                        for ordinal in 0..48 {
                            let body = if invalid && ordinal % 5 == 0 {
                                "missing"
                            } else if page == 0 {
                                "|helper|::identity::<u64>(value)"
                            } else {
                                "identity::<u64>(value)"
                            };
                            write!(
                                source,
                                " machine read{ordinal}(value: u64) -> u64 {{ {body} }}"
                            )
                            .unwrap();
                        }
                        let id = files
                            .add_with_metadata(
                                std::path::Path::new(root).join(file),
                                source.clone(),
                                root.into(),
                                None,
                                source_admission::SourceOrigin::User,
                            )
                            .source_id;
                        if page > 0 {
                            syntax.begin_page(page as u32 + 1);
                        }
                        let mut scratch = tokens::TokenScratch::default();
                        let tokens = source_lexer::lex_unit_reusing(&source, &mut scratch).unwrap();
                        source_parser::parse_into(&mut syntax, id, &tokens).unwrap();
                    }
                    let program = resolve_to_side_table(ResolutionRequest {
                        syntax,
                        sources: Some(files.into()),
                        top_level_bindings: Vec::new(),
                    });
                    assert_eq!(
                        program.side_table.is_ok(),
                        !invalid,
                        "{:?}",
                        program.side_table.refusals()
                    );
                    program.side_table
                })
        };
        let single = run(1);
        let parallel = run(16);
        assert_eq!(single, parallel);
        assert_eq!(
            record_storage::encode(&single, Default::default()).unwrap(),
            record_storage::encode(&parallel, Default::default()).unwrap()
        );
    }
}

#[test]
fn deferred_wave_determinism_twins() {
    use crate::source_inputs::SourceMap;
    use source_text::{SourceId, SourceSpan, Span};
    use std::fmt::Write;
    use syntax_trees::SyntaxTrees;

    for invalid in [false, true] {
        let mut app =
            "use helpers.omg as helpers; trait Checks { machine check() -> u64; }".to_owned();
        let mut library = "trait Service { machine run() -> u64; }".to_owned();
        // Each root wakes a registered test, then a helper, then a leaf.
        // All roots also wake the same test across chunk boundaries.
        for ordinal in 0..32 {
            let active = if invalid && ordinal == 3 {
                "missing_active"
            } else {
                "value"
            };
            let leaf = if invalid && ordinal == 19 {
                "missing_leaf"
            } else {
                "value"
            };
            write!(app, " machine root{ordinal}(value: u64) -> u64 {{ test{ordinal}() + test0() + {active} }}
                machine test{ordinal}() -> u64 satisfies Checks::check {{ |helpers|::helper{ordinal}() }}").unwrap();
            write!(
                library,
                " public machine helper{ordinal}() -> u64 {{ leaf{ordinal}(1) }}
                machine leaf{ordinal}(value: u64) -> u64 {{ {leaf} }}"
            )
            .unwrap();
        }
        // Resume with a full wave of pinned conformances. Both inline bodies
        // and selections must wake their respective targets on the next wave.
        for ordinal in 0..16 {
            write!(
                library,
                " machine target{ordinal}() -> u64 {{ {ordinal} }}
                Provider{ordinal} satisfies Service {{ "
            )
            .unwrap();
            if ordinal % 2 == 0 {
                write!(library, "Service::run = target{ordinal}; }}").unwrap();
            } else {
                write!(library, "machine run() -> u64 {{ target{ordinal}() }} }}").unwrap();
            }
        }
        app.push_str(" machine dormant_test() -> u64 satisfies Checks::check { missing_test }");
        library.push_str(" machine dormant_helper() -> u64 { missing_helper }");
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut files = SourceMap::default();
                    let mut syntax = SyntaxTrees::new(SourceId(0));
                    let mut scratch = tokens::TokenScratch::default();
                    let mut add = |path: &str, source: &str, page| {
                        let id = files
                            .add_with_metadata(
                                std::path::PathBuf::from(path),
                                source.to_owned(),
                                "app".into(),
                                None,
                                source_admission::SourceOrigin::User,
                            )
                            .source_id;
                        if page > 1 {
                            syntax.begin_page(page);
                        }
                        let tokens = source_lexer::lex_unit_reusing(source, &mut scratch).unwrap();
                        source_parser::parse_into(&mut syntax, id, &tokens).unwrap();
                        id
                    };
                    let author = add("app/main.omg", &app, 1);
                    let library_id = add("app/helpers.omg", &library, 2);
                    let groups = TestGroups {
                        registrations: vec![TestGroupRequest {
                            author,
                            path: "Checks::check",
                            applied_member: None,
                            disabled: true,
                        }],
                        ..Default::default()
                    };
                    let mut mask = vec![false; library_id.0 + 1];
                    mask[library_id.0] = true;
                    let (mut program, paused) = resolve_side_table_with_deferred_stdlib(
                        ResolutionRequest {
                            syntax,
                            sources: Some(files.into()),
                            top_level_bindings: Vec::new(),
                        },
                        ResolutionOptions {
                            imported_interfaces: &[],
                            deferred_test_groups: Some(&groups),
                            deferred_stdlib_sources: Some(&mask),
                        },
                    );
                    let providers: Vec<_> = program
                        .ast
                        .root_item_handles()
                        .iter()
                        .copied()
                        .filter(|&item| {
                            matches!(
                                program.ast.root_item(item),
                                syntax_trees::item::Item::Conformance(_)
                            )
                        })
                        .map(|item| program.item_symbol(item).unwrap())
                        .collect();
                    assert_eq!(providers.len(), 16);
                    finish_deferred_stdlib_resolution(&mut program, paused.unwrap(), &providers);
                    let table = &program.side_table;
                    assert_eq!(table.registered_test_machines.len(), 33);
                    let dormant: Vec<_> = program
                        .ast
                        .root_item_handles()
                        .iter()
                        .copied()
                        .filter(|&item| {
                            program
                                .ast
                                .root_item(item)
                                .as_machine()
                                .is_some_and(|machine| {
                                    machine.name.as_str(&program.ast).starts_with("dormant_")
                                })
                        })
                        .map(|item| program.item_symbol(item).unwrap())
                        .collect();
                    assert_eq!(dormant.len(), 2);
                    assert_eq!(table.deferred_body_symbols, dormant);
                    assert_eq!(table.is_ok(), !invalid, "{:?}", table.refusals());
                    if invalid {
                        let expected = [
                            (author, &app, "missing_active"),
                            (library_id, &library, "missing_leaf"),
                        ]
                        .map(|(id, source, name)| {
                            let start = source.find(name).unwrap();
                            (
                                ResolveRefusalKind::UndeclaredIdentifier,
                                SourceSpan::new(id, Span::new(start, start + name.len())),
                            )
                        });
                        assert_eq!(
                            table
                                .refusals()
                                .iter()
                                .map(|error| (error.kind, error.span))
                                .collect::<Vec<_>>(),
                            expected
                        );
                    }
                    program.side_table
                })
        };
        let single = run(1);
        for workers in [4, 16] {
            let parallel = run(workers);
            assert_eq!(single, parallel);
            assert_eq!(
                record_storage::encode(&single, Default::default()).unwrap(),
                record_storage::encode(&parallel, Default::default()).unwrap()
            );
        }
    }
}
