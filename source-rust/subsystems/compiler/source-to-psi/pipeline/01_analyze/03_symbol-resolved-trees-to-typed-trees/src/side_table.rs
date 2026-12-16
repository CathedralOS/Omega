//! Additive zero-copy Stage 03 typing pass over frozen [`SyntaxTrees`] and [`ResolvedSideTable`].
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/`
//! (`type_declarations.omg` + `type_syntax.omg`): reads `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable)`
//! immutably without cloning any syntax nodes and populates [`TypedSideTable`] using pure dense `u32`
//! slot indices and flat sorted sparse tables (zero `HashMap`/`BTreeMap`).

use language_core::ReferenceAccess;
use numeric_literals::{FloatFormat, LandedIntegerType};
use source_text::SourceSpan;
use symbol_resolved_trees::side_table::{ResolvedSideTable, ResolvedSyntaxProgram, SymbolId};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, UnaryOperator,
};
use syntax_trees::item::{
    ConstDefinition, DataDefinition, DataMember, Item, ItemHandle, Machine, State, StateSignature,
    TypeAliasDefinition,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionGuardNode, TransitionTargetNode,
};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{
    CoercionEntry, CoercionKind, FieldApplicationEntry, FixedArrayExtent, REFERENCE_ACCESS_MUTABLE,
    REFERENCE_ACCESS_SHARED, TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable,
    TypedSideTableCounts,
};

#[cfg(test)]
mod tests;

/// Zero-copy typed syntax program pairing a frozen [`SyntaxTrees`], its [`DenseSyntaxIndex`],
/// Stage 02's [`ResolvedSideTable`], and Stage 03's additive [`TypedSideTable`].
#[derive(Debug, Clone)]
pub struct TypedSyntaxProgram {
    pub ast: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub resolved: ResolvedSideTable,
    pub typed: TypedSideTable,
}

impl TypedSyntaxProgram {
    /// Moves a [`ResolvedSyntaxProgram`] into Stage 03 without copying any syntax nodes,
    /// populating [`TypedSideTable`] in place over its frozen [`DenseSyntaxIndex`].
    pub fn from_resolved_program(program: ResolvedSyntaxProgram) -> Self {
        let typed = type_resolved_syntax(&program.ast, &program.dense_index, &program.side_table);
        Self {
            ast: program.ast,
            dense_index: program.dense_index,
            resolved: program.side_table,
            typed,
        }
    }

    /// Returns `true` when both Stage 02 resolution and Stage 03 typing recorded no refusals.
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.resolved.is_ok() && self.typed.is_ok()
    }

    /// Looks up the canonical [`TypeId`] assigned to `expression`.
    #[inline]
    pub fn expression_type(&self, expression: ExpressionHandle) -> Option<TypeId> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.expression_type(slot)
    }

    /// Looks up the canonical [`TypeId`] lowered for `type_reference`.
    #[inline]
    pub fn type_reference_type(&self, type_reference: TypeReferenceHandle) -> Option<TypeId> {
        let slot = self.dense_index.type_reference_slot(type_reference)?;
        self.typed.type_reference_type(slot)
    }

    /// Looks up the canonical [`TypeId`] assigned to declaration `item`.
    #[inline]
    pub fn item_type(&self, item: ItemHandle) -> Option<TypeId> {
        let slot = self.dense_index.item_slot(item)?;
        self.typed.item_type(slot)
    }

    /// Looks up the canonical [`TypeId`] bound to local declaration `statement`.
    #[inline]
    pub fn local_type(&self, statement: StatementHandle) -> Option<TypeId> {
        let slot = self.dense_index.statement_slot(statement)?;
        self.typed.local_type(slot)
    }

    /// Looks up the sparse [`CoercionEntry`] recorded for `expression`, if any.
    #[inline]
    pub fn coercion_for_expression(&self, expression: ExpressionHandle) -> Option<CoercionEntry> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.coercion_for_expression(slot)
    }

    /// Looks up the resolved member field symbol/index recorded for `expression`, if any.
    #[inline]
    pub fn member_field_for_expression(&self, expression: ExpressionHandle) -> Option<u32> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.member_field_for_expression(slot)
    }

    /// Looks up the resolved call target symbol recorded for `expression`, if any.
    #[inline]
    pub fn call_target_for_expression(&self, expression: ExpressionHandle) -> Option<u32> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.call_target_for_expression(slot)
    }

    /// Returns all Stage 03 typing refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[TypeRefusal] {
        self.typed.refusals()
    }
}

/// Runs Stage 03 additive typing over a frozen [`SyntaxTrees`], [`DenseSyntaxIndex`], and
/// Stage 02 [`ResolvedSideTable`], returning the populated [`TypedSideTable`].
pub fn type_resolved_syntax(
    ast: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> TypedSideTable {
    let counts = compute_side_table_counts(dense_index, resolved);
    let mut typer = SideTableTyper {
        ast,
        dense_index,
        resolved,
        typed: TypedSideTable::from_counts(counts),
        data_fields: Vec::new(),
        type_aliases: Vec::new(),
        active_alias_stack: Vec::new(),
        local_bindings: Vec::new(),
    };
    typer.type_declarations();
    typer.type_bodies();
    typer.typed
}

/// Zero-copy Stage 03 entry point moving a [`ResolvedSyntaxProgram`] into a [`TypedSyntaxProgram`].
pub fn type_resolved_syntax_program(program: ResolvedSyntaxProgram) -> TypedSyntaxProgram {
    TypedSyntaxProgram::from_resolved_program(program)
}

fn compute_side_table_counts(
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> TypedSideTableCounts {
    let syntax_counts = dense_index.table_counts();
    let max_symbol_raw = resolved
        .expr_syms
        .as_slice()
        .iter()
        .chain(resolved.type_syms.as_slice().iter())
        .chain(resolved.item_syms.as_slice().iter())
        .chain(resolved.local_syms.as_slice().iter())
        .copied()
        .max()
        .unwrap_or(0);
    TypedSideTableCounts {
        expression_count: syntax_counts.expression_count,
        type_reference_count: syntax_counts.type_reference_count,
        item_count: syntax_counts.item_count,
        statement_count: syntax_counts.statement_count,
        symbol_count: max_symbol_raw as usize,
    }
}

#[derive(Debug, Clone)]
struct DataFieldEntry {
    owner_symbol: u32,
    field_index: u32,
    field_name: String,
    field_type: TypeId,
}

#[derive(Debug, Clone, Copy)]
struct TypeAliasEntry {
    symbol_id: u32,
    expansion_reference: TypeReferenceHandle,
}

#[derive(Debug, Clone)]
struct LocalBindingEntry {
    symbol_id: Option<SymbolId>,
    name_text: String,
    type_id: TypeId,
}

struct SideTableTyper<'input> {
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
    typed: TypedSideTable,
    data_fields: Vec<DataFieldEntry>,
    type_aliases: Vec<TypeAliasEntry>,
    active_alias_stack: Vec<u32>,
    local_bindings: Vec<LocalBindingEntry>,
}

impl<'input> SideTableTyper<'input> {
    fn record_refusal(
        &mut self,
        kind: TypeRefusalKind,
        span: SourceSpan,
        expected_type: Option<TypeId>,
        found_type: Option<TypeId>,
    ) {
        self.typed.record_refusal(TypeRefusal {
            kind,
            span,
            expected_type,
            found_type,
        });
    }

    fn bind_symbol_type(&mut self, symbol: SymbolId, type_id: TypeId) {
        let slot = symbol.zero_based_index();
        self.typed.symbol_types.ensure_slot_capacity(slot + 1);
        if self.typed.sym_storage_usage.len() <= slot {
            self.typed.sym_storage_usage.resize(slot + 1, 0);
        }
        let _ = self.typed.bind_symbol_type(slot as u32, type_id);
    }

    fn symbol_type(&self, symbol: SymbolId) -> Option<TypeId> {
        self.typed.symbol_type(symbol.zero_based_index() as u32)
    }

    fn record_alias(&mut self, entry: TypeAliasEntry) {
        if self
            .type_aliases
            .last()
            .is_none_or(|last| last.symbol_id < entry.symbol_id)
        {
            self.type_aliases.push(entry);
            return;
        }
        match self
            .type_aliases
            .binary_search_by_key(&entry.symbol_id, |existing| existing.symbol_id)
        {
            Ok(position) => self.type_aliases[position] = entry,
            Err(position) => self.type_aliases.insert(position, entry),
        }
    }

    fn find_alias(&self, symbol_id: u32) -> Option<TypeReferenceHandle> {
        let position = self
            .type_aliases
            .binary_search_by_key(&symbol_id, |entry| entry.symbol_id)
            .ok()?;
        Some(self.type_aliases[position].expansion_reference)
    }

    fn record_data_field(&mut self, entry: DataFieldEntry) {
        let key = (entry.owner_symbol, entry.field_index);
        if self
            .data_fields
            .last()
            .is_none_or(|last| (last.owner_symbol, last.field_index) < key)
        {
            self.data_fields.push(entry);
            return;
        }
        match self.data_fields.binary_search_by_key(&key, |existing| {
            (existing.owner_symbol, existing.field_index)
        }) {
            Ok(position) => self.data_fields[position] = entry,
            Err(position) => self.data_fields.insert(position, entry),
        }
    }

    fn lookup_data_field_by_name(
        &self,
        owner_symbol: u32,
        field_name: &str,
    ) -> Option<(u32, TypeId)> {
        let start = self
            .data_fields
            .partition_point(|entry| entry.owner_symbol < owner_symbol);
        for entry in &self.data_fields[start..] {
            if entry.owner_symbol != owner_symbol {
                break;
            }
            if entry.field_name == field_name {
                return Some((entry.field_index, entry.field_type));
            }
        }
        None
    }

    fn lookup_data_field_by_position(
        &self,
        owner_symbol: u32,
        position: u32,
    ) -> Option<(u32, TypeId)> {
        let key = (owner_symbol, position);
        let found = self
            .data_fields
            .binary_search_by_key(&key, |entry| (entry.owner_symbol, entry.field_index))
            .ok()?;
        let entry = &self.data_fields[found];
        Some((entry.field_index, entry.field_type))
    }

    fn type_declarations(&mut self) {
        // First pass: register nominal data symbols and alias expansions so forward references resolve.
        for &item_handle in &self.ast.roots.items {
            let Some(symbol) = self.resolved.item_symbol(self.dense_index, item_handle) else {
                continue;
            };
            match self.ast.items.item(item_handle) {
                Item::Data(_) => {
                    let data_type = self.typed.type_pool.intern_data(symbol.raw());
                    self.bind_symbol_type(symbol, data_type);
                    if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                        let _ = self.typed.bind_item_type(item_slot, data_type);
                    }
                }
                Item::TypeAlias(alias) => {
                    self.record_alias(TypeAliasEntry {
                        symbol_id: symbol.raw(),
                        expansion_reference: alias.expansion,
                    });
                }
                _ => {}
            }
        }

        // Second pass: lower full signatures for aliases, data fields, constants, and machines.
        for &item_handle in &self.ast.roots.items {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            let item_slot = self.dense_index.item_slot(item_handle);
            match self.ast.items.item(item_handle) {
                Item::TypeAlias(alias) => self.type_alias_declaration(alias, symbol, item_slot),
                Item::Data(data) => self.type_data_declaration(data, symbol),
                Item::Const(constant) => self.type_const_declaration(constant, symbol, item_slot),
                Item::Machine(machine) => {
                    self.type_machine_declaration(machine, symbol, item_slot);
                }
                _ => {}
            }
        }
    }

    fn type_alias_declaration(
        &mut self,
        alias: &TypeAliasDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let Some(alias_symbol) = symbol else {
            return;
        };
        if let Some(expanded_type) =
            self.resolve_alias_type(alias_symbol.raw(), alias.name.source_span())
        {
            self.bind_symbol_type(alias_symbol, expanded_type);
            if let Some(slot) = item_slot {
                let _ = self.typed.bind_item_type(slot, expanded_type);
            }
        }
    }

    fn resolve_alias_type(&mut self, symbol_id: u32, span: SourceSpan) -> Option<TypeId> {
        if self.active_alias_stack.contains(&symbol_id) {
            self.record_refusal(TypeRefusalKind::AliasCycle, span, None, None);
            return None;
        }
        let expansion_reference = self.find_alias(symbol_id)?;
        self.active_alias_stack.push(symbol_id);
        let lowered = self.lower_type_reference(expansion_reference, span);
        self.active_alias_stack.pop();
        lowered
    }

    fn type_data_declaration(&mut self, data: &DataDefinition, symbol: Option<SymbolId>) {
        let Some(owner_symbol) = symbol else {
            return;
        };
        let mut field_index: u32 = 0;
        for member in self.ast.items.data_members(data.members) {
            if let DataMember::Field(field) = member {
                if let Some(field_type) =
                    self.lower_type_reference(field.type_reference, field.name.source_span())
                {
                    let field_name = field.name.as_str(self.ast).to_owned();
                    self.record_data_field(DataFieldEntry {
                        owner_symbol: owner_symbol.raw(),
                        field_index,
                        field_name,
                        field_type,
                    });
                }
                field_index = field_index.saturating_add(1);
            }
        }
    }

    fn type_const_declaration(
        &mut self,
        constant: &ConstDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let Some(const_type) =
            self.lower_type_reference(constant.type_reference, constant.name.source_span())
        else {
            return;
        };
        if let Some(const_symbol) = symbol {
            self.bind_symbol_type(const_symbol, const_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, const_type);
        }
    }

    fn type_machine_declaration(
        &mut self,
        machine: &Machine,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let state_handles = self.ast.items.state_handles(machine.states);
        let Some(&entry_state_handle) = state_handles.first() else {
            return;
        };
        let entry_state = self.ast.items.state(entry_state_handle);
        let mut parameter_types = Vec::new();
        for &parameter_handle in self.ast.items.state_parameters(entry_state.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            parameter_types.push(parameter_type);
        }
        let return_type = self
            .lower_type_reference(entry_state.return_type, machine.name.source_span())
            .unwrap_or(TypeId::UNIT);
        let machine_type = self
            .typed
            .type_pool
            .intern_machine(&parameter_types, return_type);
        if let Some(machine_symbol) = symbol {
            self.bind_symbol_type(machine_symbol, machine_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, machine_type);
        }
    }

    fn lower_state_signature_type(
        &mut self,
        signature: &StateSignature,
        span: SourceSpan,
    ) -> TypeId {
        let mut parameter_types = Vec::new();
        for &parameter_handle in self.ast.items.state_parameters(signature.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            parameter_types.push(parameter_type);
        }
        let return_type = self
            .lower_type_reference(signature.return_type, span)
            .unwrap_or(TypeId::UNIT);
        self.typed
            .type_pool
            .intern_machine(&parameter_types, return_type)
    }

    fn lower_type_reference(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return Some(TypeId::UNIT);
        }
        if let Some(slot) = self.dense_index.type_reference_slot(handle)
            && let Some(cached) = self.typed.type_reference_type(slot)
        {
            return Some(cached);
        }

        let lowered = match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Unit => Some(TypeId::UNIT),
            TypeReferenceNode::Named(identifier) => {
                let spelling = identifier.as_str(self.ast);
                if let Some(builtin) = builtin_type_from_name(spelling) {
                    Some(builtin)
                } else if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    if self.find_alias(symbol.raw()).is_some() {
                        self.resolve_alias_type(symbol.raw(), identifier.source_span())
                    } else if let Some(existing) = self.symbol_type(symbol) {
                        Some(existing)
                    } else {
                        Some(self.typed.type_pool.intern_data(symbol.raw()))
                    }
                } else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } => {
                let referent_type = self.lower_type_reference(*referee, fallback_span)?;
                let access_tag = match access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                Some(
                    self.typed
                        .type_pool
                        .intern_reference(referent_type, access_tag),
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                Some(self.typed.type_pool.intern_slice(lowered_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                let extent = match length {
                    FixedArrayLength::Literal(count) => FixedArrayExtent::Literal(*count as u64),
                    FixedArrayLength::ConstParameter(_) | FixedArrayLength::ConstCall(_) => {
                        let symbol_slot = self
                            .resolved
                            .type_symbol(self.dense_index, handle)
                            .map_or(0, SymbolId::raw);
                        FixedArrayExtent::ConstParameter { symbol_slot }
                    }
                    FixedArrayLength::Expression(expression_ref) => {
                        let type_reference_slot = self
                            .dense_index
                            .type_reference_slot(*expression_ref)
                            .unwrap_or(0);
                        FixedArrayExtent::Expression {
                            module_slot: 0,
                            type_reference_slot,
                        }
                    }
                };
                let interned = self.typed.type_pool.intern_array(lowered_element, extent);
                if interned.is_none() {
                    self.record_refusal(
                        TypeRefusalKind::InvalidArrayExtent,
                        fallback_span,
                        None,
                        None,
                    );
                }
                interned
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let owner_symbol = self
                    .resolved
                    .type_symbol(self.dense_index, handle)
                    .map(SymbolId::raw);
                let Some(owner_symbol_id) = owner_symbol else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                };
                let mut lowered_arguments = Vec::new();
                for &argument_ref in self.ast.type_references.type_reference_handles(*arguments) {
                    let argument_type =
                        self.lower_type_reference(argument_ref, base_name.source_span())?;
                    lowered_arguments.push(argument_type.raw());
                }
                Some(
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner_symbol_id, &lowered_arguments),
                )
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.lower_type_reference(*base_type, fallback_span)
            }
            TypeReferenceNode::Callable { signature } => {
                let state_signature = self.ast.items.state_signature(*signature);
                Some(self.lower_state_signature_type(state_signature, fallback_span))
            }
            TypeReferenceNode::ConstExpression(expression) => {
                self.type_expression(*expression, Some(TypeId::U64))
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::SomeOpening(_) => {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    Some(
                        self.symbol_type(symbol)
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                    )
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
        };

        if let Some(type_id) = lowered {
            if let Some(slot) = self.dense_index.type_reference_slot(handle) {
                let _ = self.typed.bind_type_reference_type(slot, type_id);
            }
            self.typed.metrics.lowered_type_refs =
                self.typed.metrics.lowered_type_refs.saturating_add(1);
        }
        lowered
    }

    fn type_bodies(&mut self) {
        for &item_handle in &self.ast.roots.items {
            match self.ast.items.item(item_handle) {
                Item::Const(constant) => {
                    let expected_type = self
                        .dense_index
                        .item_slot(item_handle)
                        .and_then(|slot| self.typed.item_type(slot));
                    let initializer = constant.value();
                    if initializer.is_valid() {
                        let _ = self.type_expression_with_expected(initializer, expected_type);
                    }
                }
                Item::Machine(machine) => {
                    for &state_handle in self.ast.items.state_handles(machine.states) {
                        let state = self.ast.items.state(state_handle);
                        self.type_state_body(state);
                    }
                }
                _ => {}
            }
        }
    }

    fn type_state_body(&mut self, state: &State) {
        let saved_scope_depth = self.local_bindings.len();
        for &parameter_handle in self.ast.items.state_parameters(state.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.local_bindings.push(LocalBindingEntry {
                symbol_id: None,
                name_text: parameter.name.as_str(self.ast).to_owned(),
                type_id: parameter_type,
            });
        }
        let return_type = self
            .lower_type_reference(state.return_type, state.name.source_span())
            .unwrap_or(TypeId::UNIT);

        for &statement_handle in self.ast.items.statements(state.statements) {
            self.type_statement(statement_handle, return_type);
        }
        self.local_bindings.truncate(saved_scope_depth);
    }

    fn lookup_local_type(&self, symbol: Option<SymbolId>, name_text: &str) -> Option<TypeId> {
        for binding in self.local_bindings.iter().rev() {
            if let Some(target_symbol) = symbol
                && binding.symbol_id == Some(target_symbol)
            {
                return Some(binding.type_id);
            }
            if !name_text.is_empty() && binding.name_text == name_text {
                return Some(binding.type_id);
            }
        }
        None
    }

    fn type_statement(&mut self, handle: StatementHandle, return_type: TypeId) {
        match self.ast.statements.statement(handle) {
            StatementNode::LocalData(local) => {
                let annotated_type = if local.type_reference.is_valid() {
                    self.lower_type_reference(local.type_reference, local.name.source_span())
                } else {
                    None
                };
                let initializer_type = if local.initial_value.is_valid() {
                    self.type_expression_with_expected(local.initial_value, annotated_type)
                } else {
                    None
                };
                let resolved_local_type = match (annotated_type, initializer_type) {
                    (Some(annotated), _) => Some(annotated),
                    (None, Some(inferred)) => Some(inferred),
                    (None, None) => {
                        self.record_refusal(
                            TypeRefusalKind::MissingAnnotation,
                            local.name.source_span(),
                            None,
                            None,
                        );
                        None
                    }
                };
                if let Some(local_type) = resolved_local_type {
                    if let Some(statement_slot) = self.dense_index.statement_slot(handle) {
                        let _ = self.typed.bind_local_type(statement_slot, local_type);
                    }
                    let local_symbol = self.resolved.local_symbol(self.dense_index, handle);
                    if let Some(symbol) = local_symbol {
                        self.bind_symbol_type(symbol, local_type);
                    }
                    self.local_bindings.push(LocalBindingEntry {
                        symbol_id: local_symbol,
                        name_text: local.name.as_str(self.ast).to_owned(),
                        type_id: local_type,
                    });
                    self.typed.metrics.local_bindings_indexed =
                        self.typed.metrics.local_bindings_indexed.saturating_add(1);
                }
            }
            StatementNode::Assignment(assignment) => {
                let target_type = self.type_expression(assignment.target, None);
                let _ = self.type_expression_with_expected(assignment.value, target_type);
            }
            StatementNode::Call(call) => {
                let _ = self.type_expression(call.expression, None);
            }
            StatementNode::Expression(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            StatementNode::Transition(transition) => {
                if let TransitionGuardNode::When(guard) = transition.guard {
                    self.check_bool_condition(guard);
                }
                for pattern in self.ast.statements.transition_patterns(transition.patterns) {
                    if pattern.subject.is_valid() {
                        let _ = self.type_expression(pattern.subject, None);
                    }
                }
                for target_handle in transition.targets() {
                    self.type_transition_target(target_handle, return_type);
                }
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self.ast.statements.dispatch(*dispatch_handle);
                for &subject in self.ast.statements.expression_handles(dispatch.subjects) {
                    let _ = self.type_expression(subject, None);
                }
                for arm in &dispatch.arms {
                    for slot in &arm.patterns {
                        self.type_match_pattern(slot.pattern);
                    }
                    if let TransitionGuardNode::When(guard) = arm.guard {
                        self.check_bool_condition(guard);
                    }
                    self.type_transition_target(arm.target, return_type);
                }
            }
            StatementNode::AssemblyFact(fact) => {
                self.check_bool_condition(fact.expression);
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let _ = self.type_expression(binding.call, None);
            }
            StatementNode::RootBinding(binding) => {
                if binding.receiver.is_valid() {
                    let _ = self.type_expression(binding.receiver, None);
                }
                if binding.implementation_operand.is_valid() {
                    let _ = self.type_expression(binding.implementation_operand, None);
                }
            }
            StatementNode::Assembly(_) | StatementNode::AuthoredAssembly(_) => {}
        }
    }

    fn type_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
        return_type: TypeId,
    ) {
        match self.ast.statements.transition_target(target_handle) {
            TransitionTargetNode::Value(expression) => {
                let _ = self.type_expression_with_expected(*expression, Some(return_type));
            }
            TransitionTargetNode::Named(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            TransitionTargetNode::Terminal => {}
        }
    }

    fn type_match_pattern(&mut self, pattern: MatchPattern) {
        match pattern {
            MatchPattern::Wildcard => {}
            MatchPattern::Value(value) => {
                let _ = self.type_expression(value, None);
            }
            MatchPattern::Destructure(destructure) => {
                if destructure.head.is_valid() {
                    let _ = self.type_expression(destructure.head, None);
                }
                for field in self.ast.expressions.match_fields(destructure.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        let _ = self.type_expression(value, None);
                    }
                }
                if destructure.guard.is_valid() {
                    self.check_bool_condition(destructure.guard);
                }
            }
        }
    }

    fn check_bool_condition(&mut self, expression: ExpressionHandle) {
        let Some(condition_type) = self.type_expression(expression, Some(TypeId::BOOL)) else {
            return;
        };
        if condition_type != TypeId::BOOL && condition_type != TypeId::NEVER {
            self.record_refusal(
                TypeRefusalKind::NonBoolCondition,
                self.ast.expressions.source_span(expression),
                Some(TypeId::BOOL),
                Some(condition_type),
            );
        }
    }

    fn type_expression_with_expected(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        let actual_type = self.type_expression(expression, expected_type)?;
        let Some(expected) = expected_type else {
            return Some(actual_type);
        };
        self.apply_expected_type(expression, expected, actual_type)
    }

    fn apply_expected_type(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
    ) -> Option<TypeId> {
        if expected == actual {
            return Some(expected);
        }
        let expression_slot = self.dense_index.expression_slot(expression);
        if actual == TypeId::NEVER {
            if let Some(slot) = expression_slot {
                self.typed.record_coercion(CoercionEntry {
                    expression_slot: slot,
                    kind: CoercionKind::NeverToExpected,
                    source_type: actual,
                    target_type: expected,
                });
            }
            return Some(expected);
        }
        match (
            self.typed.type_pool.kind(expected),
            self.typed.type_pool.kind(actual),
        ) {
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            (Some(TypeKind::Float), Some(TypeKind::UntypedFloat)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedFloatMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            _ => {}
        }

        // Mutable-to-shared reference reborrow coercion.
        if let (Some(expected_row), Some(actual_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) {
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && expected_row.data_first == actual_row.data_first
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.data_second == REFERENCE_ACCESS_MUTABLE
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::MutableToSharedReference,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Slice
                && actual_row.kind == TypeKind::Array
                && expected_row.data_first == actual_row.data_first
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::ArrayToSlice,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
        }

        self.record_refusal(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(expression),
            Some(expected),
            Some(actual),
        );
        None
    }

    fn type_expression(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return None;
        }
        let span = self.ast.expressions.source_span(handle);
        let inferred_type = match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    Some(type_id_from_landed_integer(landing.landed_type))
                } else {
                    Some(TypeId::UNTYPED_INT)
                }
            }
            ExpressionNode::Float(spelling) => {
                if let Some(format) = spelling.literal(self.ast).and_then(|lit| lit.landing()) {
                    Some(type_id_from_float_format(format))
                } else {
                    Some(TypeId::UNTYPED_FLOAT)
                }
            }
            ExpressionNode::UndeterminedNaN(format) => Some(type_id_from_float_format(*format)),
            ExpressionNode::Boolean(_) => Some(TypeId::BOOL),
            ExpressionNode::String(_) => Some(TypeId::STR),
            ExpressionNode::Name { members, .. } => {
                let resolved_symbol = self.resolved.expression_symbol(self.dense_index, handle);
                let name_text = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                    .map_or("", |ident| ident.as_str(self.ast));
                if let Some(local_type) = self.lookup_local_type(resolved_symbol, name_text) {
                    Some(local_type)
                } else if let Some(symbol) = resolved_symbol {
                    if let Some(symbol_type) = self.symbol_type(symbol) {
                        Some(symbol_type)
                    } else {
                        self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                        None
                    }
                } else {
                    self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                    None
                }
            }
            ExpressionNode::Unary(unary) => {
                let operand_type = self.type_expression(unary.operand, None)?;
                match unary.operator {
                    UnaryOperator::LogicalNot => {
                        if operand_type == TypeId::BOOL || operand_type == TypeId::NEVER {
                            Some(TypeId::BOOL)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                Some(TypeId::BOOL),
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::BitwiseNot => {
                        if self.typed.type_pool.is_integer(operand_type) {
                            Some(operand_type)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::Dereference => {
                        let Some(row) = self.typed.type_pool.row(operand_type) else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            return None;
                        };
                        if row.kind == TypeKind::Reference {
                            TypeId::new(row.data_first)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                }
            }
            ExpressionNode::Binary(binary) => {
                self.type_binary_expression(binary.left, binary.operator, binary.right, span)
            }
            ExpressionNode::Borrow(borrow) => {
                let referent_type = self.type_expression(borrow.target, None)?;
                let access_tag = match borrow.access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                Some(
                    self.typed
                        .type_pool
                        .intern_reference(referent_type, access_tag),
                )
            }
            ExpressionNode::Cast(cast) => {
                let _ = self.type_expression(cast.value, None);
                let target_type = self.lower_type_reference(cast.target_type, span);
                if target_type.is_none() {
                    self.record_refusal(TypeRefusalKind::InvalidCast, span, None, None);
                }
                target_type
            }
            ExpressionNode::Indexed(indexed) => {
                let collection_type = self.type_expression(indexed.collection, None)?;
                let carrier = self.typed.type_pool.peel_references(collection_type);
                let element_type = match self.typed.type_pool.row(carrier) {
                    Some(row) if matches!(row.kind, TypeKind::Array | TypeKind::Slice) => {
                        TypeId::new(row.data_first)
                    }
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotIndexable,
                            span,
                            None,
                            Some(collection_type),
                        );
                        None
                    }
                };
                if let Some(index_type) = self.type_expression(indexed.index, Some(TypeId::U64))
                    && !self.typed.type_pool.is_integer(index_type)
                    && index_type != TypeId::NEVER
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        self.ast.expressions.source_span(indexed.index),
                        Some(TypeId::U64),
                        Some(index_type),
                    );
                }
                element_type
            }
            ExpressionNode::Member(member) => {
                let receiver_type = self.type_expression(member.receiver, None)?;
                let carrier = self.typed.type_pool.peel_references(receiver_type);
                let Some(carrier_row) = self.typed.type_pool.row(carrier) else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                let owner_symbol = match carrier_row.kind {
                    TypeKind::Data | TypeKind::GenericInstance => carrier_row.data_first,
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        return None;
                    }
                };
                let field_lookup = if let Some(position) = member.position {
                    self.lookup_data_field_by_position(owner_symbol, position)
                } else {
                    self.lookup_data_field_by_name(owner_symbol, member.member.as_str(self.ast))
                };
                let Some((field_index, field_type)) = field_lookup else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                if let Some(expression_slot) = self.dense_index.expression_slot(handle) {
                    self.typed.record_member_field(expression_slot, field_index);
                }
                if carrier_row.kind == TypeKind::GenericInstance {
                    self.typed.record_field_application(FieldApplicationEntry {
                        receiver_type: carrier,
                        field_symbol: field_index,
                        field_type,
                    });
                }
                Some(field_type)
            }
            ExpressionNode::Call(call) => {
                let target_symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.callee)
                            })
                            .flatten()
                    });
                if let (Some(expression_slot), Some(symbol)) =
                    (self.dense_index.expression_slot(handle), target_symbol)
                {
                    self.typed.record_call_target(expression_slot, symbol.raw());
                }
                let callee_type = if let Some(symbol) = target_symbol {
                    self.symbol_type(symbol)
                } else if call.callee.is_valid() {
                    self.type_expression(call.callee, None)
                } else {
                    None
                };
                let Some(signature_type) = callee_type else {
                    self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
                    return None;
                };
                let Some(signature_row) = self.typed.type_pool.row(signature_type) else {
                    self.record_refusal(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(signature_type),
                    );
                    return None;
                };
                if signature_row.kind != TypeKind::Machine {
                    self.record_refusal(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(signature_type),
                    );
                    return None;
                }
                let parameter_raw_types: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(signature_row.data_first, signature_row.data_second)
                    .to_vec();
                let argument_handles = self.ast.expressions.expression_handles(call.arguments);
                if argument_handles.len() != parameter_raw_types.len() {
                    self.record_refusal(
                        TypeRefusalKind::ArityMismatch,
                        span,
                        None,
                        Some(signature_type),
                    );
                }
                for (index, &argument_handle) in argument_handles.iter().enumerate() {
                    let formal_type = parameter_raw_types
                        .get(index)
                        .copied()
                        .and_then(TypeId::new);
                    let _ = self.type_expression_with_expected(argument_handle, formal_type);
                }
                TypeId::new(signature_row.data_third)
            }
            ExpressionNode::StructLiteral(struct_literal) => {
                let nominal_type = if struct_literal.application_type.is_valid() {
                    self.lower_type_reference(struct_literal.application_type, span)
                } else if let Some(symbol) =
                    self.resolved.expression_symbol(self.dense_index, handle)
                {
                    self.symbol_type(symbol)
                        .or_else(|| Some(self.typed.type_pool.intern_data(symbol.raw())))
                } else {
                    None
                };
                let owner_symbol = nominal_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                    .map(|row| row.data_first);
                for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                    let expected_field_type = owner_symbol.and_then(|owner| {
                        self.lookup_data_field_by_name(owner, field.name.as_str(self.ast))
                            .map(|(_, field_type)| field_type)
                    });
                    if owner_symbol.is_some() && expected_field_type.is_none() {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            field.name.source_span(),
                            nominal_type,
                            None,
                        );
                    }
                    let _ = self.type_expression_with_expected(field.value, expected_field_type);
                }
                nominal_type
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let element_handles = self.ast.expressions.expression_handles(*elements);
                let expected_element = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Array | TypeKind::Slice))
                    .and_then(|row| TypeId::new(row.data_first));
                let mut unified_element = expected_element;
                for &element_handle in element_handles {
                    if let Some(element_type) =
                        self.type_expression_with_expected(element_handle, unified_element)
                    {
                        unified_element = match unified_element {
                            None => Some(element_type),
                            Some(current) => {
                                self.typed.type_pool.unify_types(current, element_type)
                            }
                        };
                    }
                }
                let final_element = unified_element.unwrap_or(TypeId::UNIT);
                self.typed.type_pool.intern_array(
                    final_element,
                    FixedArrayExtent::Literal(element_handles.len() as u64),
                )
            }
            ExpressionNode::Block(block) => {
                let saved_scope_depth = self.local_bindings.len();
                for &statement_handle in self.ast.statements.block_statements(block.statements) {
                    self.type_statement(statement_handle, expected_type.unwrap_or(TypeId::UNIT));
                }
                let result = if block.tail.is_valid() {
                    self.type_expression_with_expected(block.tail, expected_type)
                } else {
                    Some(TypeId::UNIT)
                };
                self.local_bindings.truncate(saved_scope_depth);
                result
            }
            ExpressionNode::Match(match_expression) => {
                for &capture_handle in self.ast.expressions.match_captures(*match_expression) {
                    let subject = self.ast.expressions.match_subject(capture_handle).subject;
                    let _ = self.type_expression(subject, None);
                }
                let mut unified_result = expected_type;
                for arm in self.ast.expressions.match_arms(match_expression.arms) {
                    for &pattern in self.ast.expressions.match_patterns(arm.patterns) {
                        self.type_match_pattern(pattern);
                    }
                    if arm.guard.is_valid() {
                        self.check_bool_condition(arm.guard);
                    }
                    if let Some(arm_type) =
                        self.type_expression_with_expected(arm.value, unified_result)
                    {
                        unified_result = match unified_result {
                            None => Some(arm_type),
                            Some(current) => self.typed.type_pool.unify_types(current, arm_type),
                        };
                    }
                }
                unified_result
            }
            ExpressionNode::Range(range) => {
                let start_type = self.type_expression(range.start, None);
                let end_type = self.type_expression_with_expected(range.end, start_type);
                start_type.or(end_type)
            }
            ExpressionNode::Membership(membership) => {
                let _ = self.type_expression(membership.value, None);
                Some(TypeId::BOOL)
            }
            ExpressionNode::ZeroValue(type_ref) | ExpressionNode::TypeExpression(type_ref) => {
                self.lower_type_reference(*type_ref, span)
            }
            ExpressionNode::SavedSubject(saved) => {
                let subject = self.ast.expressions.match_subject(saved.capture).subject;
                self.dense_index
                    .expression_slot(subject)
                    .and_then(|slot| self.typed.expression_type(slot))
            }
            ExpressionNode::Atomic(atomic) => {
                let _ = self.type_expression(atomic.value, None);
                self.type_expression(atomic.result, expected_type)
            }
            ExpressionNode::RequirementBinding(binding) => {
                self.type_expression(binding.machine, None)
            }
        };

        if let Some(type_id) = inferred_type {
            if let Some(slot) = self.dense_index.expression_slot(handle) {
                let _ = self.typed.bind_expression_type(slot, type_id);
            }
            self.typed.metrics.typed_expressions =
                self.typed.metrics.typed_expressions.saturating_add(1);
        }
        inferred_type
    }

    fn type_binary_expression(
        &mut self,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
    ) -> Option<TypeId> {
        match operator {
            BinaryOperator::And | BinaryOperator::Or => {
                self.check_bool_condition(left_handle);
                self.check_bool_condition(right_handle);
                Some(TypeId::BOOL)
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let left_type = self.type_expression(left_handle, None)?;
                let right_type = self.type_expression(right_handle, None)?;
                if let Some(unified) = self.typed.type_pool.unify_types(left_type, right_type) {
                    let _ = self.apply_expected_type(left_handle, unified, left_type);
                    let _ = self.apply_expected_type(right_handle, unified, right_type);
                    Some(TypeId::BOOL)
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    None
                }
            }
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight => {
                let left_type = self.type_expression(left_handle, None)?;
                let right_type = self.type_expression(right_handle, None)?;
                let is_bitwise = matches!(
                    operator,
                    BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseXor
                        | BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight
                );
                let valid_operand = |pool: &typed_trees::side_table::TypePool, ty: TypeId| {
                    if is_bitwise {
                        pool.is_integer(ty)
                    } else {
                        pool.is_numeric(ty)
                    }
                };
                if !valid_operand(&self.typed.type_pool, left_type)
                    || !valid_operand(&self.typed.type_pool, right_type)
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidOperator,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    return None;
                }
                if let Some(unified) = self.typed.type_pool.unify_types(left_type, right_type) {
                    let _ = self.apply_expected_type(left_handle, unified, left_type);
                    let _ = self.apply_expected_type(right_handle, unified, right_type);
                    Some(unified)
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    None
                }
            }
        }
    }
}

fn builtin_type_from_name(name: &str) -> Option<TypeId> {
    match name {
        "unit" => Some(TypeId::UNIT),
        "bool" => Some(TypeId::BOOL),
        "never" => Some(TypeId::NEVER),
        "str" => Some(TypeId::STR),
        "u8" => Some(TypeId::U8),
        "u16" => Some(TypeId::U16),
        "u32" => Some(TypeId::U32),
        "u64" => Some(TypeId::U64),
        "i8" => Some(TypeId::I8),
        "i16" => Some(TypeId::I16),
        "i32" => Some(TypeId::I32),
        "i64" => Some(TypeId::I64),
        "address" | "usize" => Some(TypeId::ADDRESS),
        "isize" => Some(TypeId::ISIZE),
        "f32" => Some(TypeId::F32),
        "f64" => Some(TypeId::F64),
        _ => None,
    }
}

fn type_id_from_landed_integer(landed: LandedIntegerType) -> TypeId {
    if matches!(landed, LandedIntegerType::Addr) {
        return TypeId::ADDRESS;
    }
    match (landed.is_signed(), landed.bit_width()) {
        (false, Some(8)) => TypeId::U8,
        (false, Some(16)) => TypeId::U16,
        (false, Some(32)) => TypeId::U32,
        (false, Some(64)) => TypeId::U64,
        (true, Some(8)) => TypeId::I8,
        (true, Some(16)) => TypeId::I16,
        (true, Some(32)) => TypeId::I32,
        (true, Some(64)) => TypeId::I64,
        _ => TypeId::UNTYPED_INT,
    }
}

fn type_id_from_float_format(format: FloatFormat) -> TypeId {
    match format {
        FloatFormat::F32 => TypeId::F32,
        FloatFormat::F64 => TypeId::F64,
    }
}
