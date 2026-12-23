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

/// Disjoint mutable sink over [`ResolvedSideTable`] paired with a frozen [`DenseSyntaxIndex`],
/// allowing Stage 02 passes to borrow `&SyntaxTrees` directly without cloning AST nodes.
/// Sparse per-chunk dense-slot writes collected during parallel Pass-2 body resolution.
///
/// Small bodies (`<= MAP_THRESHOLD` writes) scan their contiguous L1-hot tail directly
/// with zero hashing or `clear()` overhead. Giant bodies lazily populate `body_expr_map`
/// / `body_type_map` so lookups remain O(1) without O(N^2) scans.
pub(super) struct ParallelBodyOverlay<'a> {
    pub(super) base_side_table: &'a ResolvedSideTable,
    pub(super) expr_writes: Vec<(u32, u32)>,
    pub(super) type_writes: Vec<(u32, u32)>,
    pub(super) local_writes: Vec<(u32, u32)>,
    body_expr_start: usize,
    body_type_start: usize,
    body_expr_map_indexed: usize,
    body_type_map_indexed: usize,
    body_expr_map: arena::FlatFnvMap<u32, u32>,
    body_type_map: arena::FlatFnvMap<u32, u32>,
    param_span_first: arena::FlatFnvMap<(u32, u64), u32>,
    param_span_next: Vec<u32>,
    param_span_indexed: usize,
}

const OVERLAY_MAP_THRESHOLD: usize = 32;

#[inline]
pub(super) fn span_lookup_key(span: source_text::SourceSpan) -> (u32, u64) {
    (
        span.source_id.0 as u32,
        ((span.span.start as u64) << 32) | (span.span.end as u64 & 0xffff_ffff),
    )
}

impl<'a> ParallelBodyOverlay<'a> {
    #[inline]
    pub(super) fn with_capacity(
        base_side_table: &'a ResolvedSideTable,
        estimated_items: usize,
    ) -> Self {
        Self {
            base_side_table,
            expr_writes: Vec::with_capacity(estimated_items.saturating_mul(24)),
            type_writes: Vec::with_capacity(estimated_items.saturating_mul(8)),
            local_writes: Vec::with_capacity(estimated_items.saturating_mul(4)),
            body_expr_start: 0,
            body_type_start: 0,
            body_expr_map_indexed: 0,
            body_type_map_indexed: 0,
            body_expr_map: arena::FlatFnvMap::new(),
            body_type_map: arena::FlatFnvMap::new(),
            param_span_first: arena::FlatFnvMap::new(),
            param_span_next: Vec::new(),
            param_span_indexed: 0,
        }
    }

    #[inline]
    pub(super) fn begin_body(&mut self) {
        self.body_expr_start = self.expr_writes.len();
        self.body_type_start = self.type_writes.len();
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
    pub(super) fn sync_parameter_symbols(
        &mut self,
        parameter_symbols: &[(source_text::SourceSpan, SymbolId)],
    ) {
        if self.param_span_indexed >= parameter_symbols.len() {
            return;
        }
        let start = self.param_span_indexed;
        if self.param_span_next.len() < parameter_symbols.len() {
            self.param_span_next
                .resize(parameter_symbols.len(), u32::MAX);
        }
        for (index, &(span, _)) in parameter_symbols.iter().enumerate().skip(start) {
            let key = span_lookup_key(span);
            if let Some(&existing_first) = self.param_span_first.get(key) {
                // Append in declaration order so traversal preserves first-match semantics.
                let mut tail = existing_first as usize;
                while self.param_span_next[tail] != u32::MAX {
                    tail = self.param_span_next[tail] as usize;
                }
                self.param_span_next[tail] = index as u32;
            } else {
                self.param_span_first.insert(key, index as u32);
            }
        }
        self.param_span_indexed = parameter_symbols.len();
    }

    #[inline]
    pub(super) fn parameter_symbol(
        &mut self,
        parameter_symbols: &[(source_text::SourceSpan, SymbolId)],
        span: source_text::SourceSpan,
    ) -> Option<SymbolId> {
        self.sync_parameter_symbols(parameter_symbols);
        let mut cursor = *self.param_span_first.get(span_lookup_key(span))?;
        while cursor != u32::MAX {
            let (entry_span, sym) = parameter_symbols[cursor as usize];
            if entry_span == span {
                return Some(sym);
            }
            cursor = self.param_span_next[cursor as usize];
        }
        None
    }

    #[inline]
    pub(super) fn find_matching_parameter_symbol(
        &mut self,
        parameter_symbols: &[(source_text::SourceSpan, SymbolId)],
        span: source_text::SourceSpan,
        predicate: impl Fn(SymbolId) -> bool,
    ) -> Option<SymbolId> {
        self.sync_parameter_symbols(parameter_symbols);
        let mut cursor = *self.param_span_first.get(span_lookup_key(span))?;
        while cursor != u32::MAX {
            let (entry_span, sym) = parameter_symbols[cursor as usize];
            if entry_span == span && predicate(sym) {
                return Some(sym);
            }
            cursor = self.param_span_next[cursor as usize];
        }
        None
    }

    #[inline]
    pub(super) fn into_writes(self) -> (Vec<(u32, u32)>, Vec<(u32, u32)>, Vec<(u32, u32)>) {
        (self.expr_writes, self.type_writes, self.local_writes)
    }
}

pub(super) struct ResolveSink<'a> {
    pub(super) dense_index: &'a DenseSyntaxIndex,
    pub(super) side_table: &'a mut ResolvedSideTable,
    pub(super) member_types: Option<Vec<SymbolId>>, // Worklist populated by `bind_type_symbol` only during `resolve_member_types` queries.
    pub(super) parallel_overlay: Option<ParallelBodyOverlay<'a>>, // Present only on parallel Pass-2 body chunks.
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
    pub(super) fn bind_expression_symbol(
        &mut self,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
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
        if let Some(overlay) = &mut self.parallel_overlay {
            if let Some(symbol) = overlay.parameter_symbol(&self.side_table.parameter_symbols, span)
            {
                return Some(symbol);
            }
            return overlay.base_side_table.parameter_symbol(span);
        }
        self.side_table.parameter_symbol(span)
    }

    #[inline]
    pub(super) fn item_symbol(&self, item: ItemHandle) -> Option<SymbolId> {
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
        self.side_table
            .record_call_route(self.dense_index, expression, route)
    }
}

/// Resolve a [`ResolutionRequest`] directly into a zero-copy [`ResolvedSyntaxProgram`]
/// without cloning or mutating syntax nodes.
///
/// Callers check [`ResolvedSyntaxProgram::is_ok`] and inspect
/// `program.side_table.refusals()` for fail-closed Stage 02 resolution diagnostics.
pub fn resolve_to_side_table(request: ResolutionRequest) -> ResolvedSyntaxProgram {
    resolve(request, &[], None, &mut Vec::new(), false, None)
}

/// Resolve a [`ResolutionRequest`] with pre-verified upstream Section 6 `.psi`
/// [`ImportedInterfaceSummary`] records indexed directly into Stage 02 in O(interface size)
/// without lexing, parsing, or resolving upstream bodies.
///
/// Fails closed by recording [`ResolveRefusalKind::InvalidImportedInterface`] if any imported
/// summary carries zero cryptographic commitments, empty declaration names, or non-canonical
/// `decl_id` ordering.
pub fn resolve_to_side_table_with_imported_interfaces(
    request: ResolutionRequest,
    imported_interfaces: &[ImportedInterfaceSummary],
) -> ResolvedSyntaxProgram {
    resolve(
        request,
        imported_interfaces,
        None,
        &mut Vec::new(),
        false,
        None,
    )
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
                            (*source == author && key == alias).then_some(*target)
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

/// Resolve a [`ResolutionRequest`] with imported interfaces while deferring body resolution
/// for the specified root machine handles (e.g. disabled registered test groups) unless
/// referenced by resolved code.
pub fn resolve_to_side_table_with_imported_interfaces_and_deferred_bodies(
    request: ResolutionRequest,
    imported_interfaces: &[ImportedInterfaceSummary],
    groups: &TestGroups<'_>,
) -> ResolvedSyntaxProgram {
    resolve(
        request,
        imported_interfaces,
        None,
        &mut Vec::new(),
        false,
        Some(groups),
    )
}

/// A selected Product header and the types a declaration description observes.
pub struct MemberTypes {
    pub owner: ItemHandle,
    pub references: Vec<(TypeReferenceHandle, source_text::SourceSpan)>,
}

/// Only resolve the requested member's declaration types and dependencies.
/// This result cannot replace resolution of executable bodies.
pub fn resolve_member_types(
    request: ResolutionRequest,
    member: &MemberTypes,
) -> ResolvedMemberTypes {
    let mut declarations = Vec::new();
    let program = resolve(request, &[], Some(member), &mut declarations, false, None);
    ResolvedMemberTypes {
        program,
        declarations,
    }
}

pub fn index_product_declarations(request: ResolutionRequest) -> ResolvedSyntaxProgram {
    resolve(request, &[], None, &mut Vec::new(), true, None)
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

fn resolve(
    request: ResolutionRequest,
    imported_interfaces: &[ImportedInterfaceSummary],
    member: Option<&MemberTypes>,
    declarations: &mut Vec<ItemHandle>,
    index_only: bool,
    groups: Option<&TestGroups<'_>>,
) -> ResolvedSyntaxProgram {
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
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            member_types: member.map(|_| Vec::new()),
            parallel_overlay: None,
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
            return program;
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
        } else {
            let deferred = groups
                .zip(sources.as_deref())
                .map(|(groups, files)| {
                    resolve_test_groups(ast, &mut sink, &mut symbol_index, files, groups)
                })
                .unwrap_or_default();
            bodies::resolve_all_bodies(ast, &mut sink, &mut symbol_index, &deferred);
        }
        symbol_index.publish_intrinsics(sink.side_table);
    }

    program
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
                    record.source_id,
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
                            record.source_id,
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
            record.source_id,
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
                    qualified_member: Some(Box::new(make_ident(member, policies))),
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
            conformance_bounds: Vec::new(),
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

            let sig = syntax.items.insert_state_signature(&StateSignature {
                name: make_ident("spawn_worker", thread_source),
                ..Default::default()
            });
            let sig_slot = syntax.items.append_state_signature_handle(sig);
            let trait_machines = HandleSpan::from_parts(sig_slot, 1);
            syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("WorkerPoolSpawner", thread_source),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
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
            let param_slot = syntax.items.append_type_parameter(TypeParameter {
                name: make_ident("Spawn", pool_source),
                kind: TypeParameterKind::Const {
                    type_reference: type_ref,
                },
                ..Default::default()
            });
            let type_params = HandleSpan::from_parts(param_slot, 1);
            let state_name = make_ident("start_worker_group", pool_source);
            let state = syntax.items.insert_state(&State {
                name: state_name.clone(),
                ..Default::default()
            });
            let state_slot = syntax.items.append_state_handle(state);
            syntax.push_root_item(Item::Machine(Machine {
                name: state_name,
                type_parameters: type_params,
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
                conformance_bounds: Vec::new(),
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
            let sig = syntax.items.insert_state_signature(&StateSignature {
                name: make_ident("observe_target", source),
                invokes: HandleSpan::from_parts(invoke_slot, 1),
                ..Default::default()
            });
            let sig_slot = syntax.items.append_state_signature_handle(sig);
            syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("SelectedObserveTarget", source),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::from_parts(sig_slot, 1),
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
}
