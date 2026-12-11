use crate::source_state::name::Identifier;
use crate::source_state::remapped;
use crate::source_state::spelled_declarations::insert_handle_ordered;
use arena::{Handle, HandleSpan, RetainedArena as Arena};
use source_text::SourceSpan;
use std::hash::BuildHasher;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;
pub(crate) mod assembly;
pub(crate) mod payloads;
use crate::source_state::expression::ExpressionHandle;
pub use assembly::{AssemblyBlock, AssemblyControlFlow, AssemblyControlPoint, AssemblyExit};

pub type StatementHandle = Handle<StatementNode>;

pub type TransitionTargetHandle = Handle<TransitionTargetNode>;

#[derive(Debug, Clone, Default)]
struct LocalSymbolIndex {
    slots: Vec<Option<(SymbolHandle, Vec<StatementHandle>)>>,
    len: usize,
}

impl LocalSymbolIndex {
    #[inline]
    fn hash_symbol(symbol: SymbolHandle) -> usize {
        arena::BuildIndexHasher.hash_one(symbol) as usize
    }

    fn get(&self, symbol: SymbolHandle) -> Option<&[StatementHandle]> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & mask;
        while let Some((existing, rows)) = &self.slots[slot_index] {
            if *existing == symbol {
                return Some(rows.as_slice());
            }
            slot_index = (slot_index + 1) & mask;
        }
        None
    }

    fn get_mut(&mut self, symbol: SymbolHandle) -> Option<&mut Vec<StatementHandle>> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & mask;
        while let Some((existing, _)) = &self.slots[slot_index] {
            if *existing == symbol {
                return Some(&mut self.slots[slot_index].as_mut().expect("occupied slot").1);
            }
            slot_index = (slot_index + 1) & mask;
        }
        None
    }

    fn entry_or_default(&mut self, symbol: SymbolHandle) -> &mut Vec<StatementHandle> {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & mask;
        while let Some((existing, _)) = &self.slots[slot_index] {
            if *existing == symbol {
                return &mut self.slots[slot_index].as_mut().expect("occupied slot").1;
            }
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((symbol, Vec::new()));
        self.len += 1;
        &mut self.slots[slot_index].as_mut().expect("inserted slot").1
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut next: Vec<Option<(SymbolHandle, Vec<StatementHandle>)>> =
            Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            if entry.1.is_empty() {
                self.len -= 1;
                continue;
            }
            let mut slot_index = Self::hash_symbol(entry.0) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
        }
        self.slots = next;
    }
}

#[derive(Debug, Clone)]
pub struct StatementTable {
    assembly_graphs: Arena<AssemblyControlFlow>,
    assembly_blocks: Arena<AssemblyBlock>,
    statements: Arena<StatementNode>,
    locals_by_symbol: Arc<LocalSymbolIndex>,
    expression_handles: Arena<ExpressionHandle>,
    name_path_members: Arena<Identifier>,
    transition_targets: Arena<TransitionTargetNode>,
    transition_patterns: Arena<TransitionPattern>,
    outcome_proof_selectors: Arena<OutcomeProofSelector>,
}

impl PartialEq for StatementTable {
    fn eq(&self, other: &Self) -> bool {
        self.assembly_graphs == other.assembly_graphs
            && self.assembly_blocks == other.assembly_blocks
            && self.statements == other.statements
            && self.expression_handles == other.expression_handles
            && self.name_path_members == other.name_path_members
            && self.transition_targets == other.transition_targets
            && self.transition_patterns == other.transition_patterns
            && self.outcome_proof_selectors == other.outcome_proof_selectors
    }
}

impl Eq for StatementTable {}

impl record_storage::Record for StatementTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.assembly_graphs.write(output)?;
            self.assembly_blocks.write(output)?;
            self.statements.write(output)?;
            self.expression_handles.write(output)?;
            self.name_path_members.write(output)?;
            self.transition_targets.write(output)?;
            self.transition_patterns.write(output)?;
            self.outcome_proof_selectors.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let assembly_graphs = Arena::<AssemblyControlFlow>::read(input)?;
            let assembly_blocks = Arena::<AssemblyBlock>::read(input)?;
            let statements = Arena::<StatementNode>::read(input)?;
            let expression_handles = Arena::<ExpressionHandle>::read(input)?;
            let name_path_members = Arena::<Identifier>::read(input)?;
            let transition_targets = Arena::<TransitionTargetNode>::read(input)?;
            let transition_patterns = Arena::<TransitionPattern>::read(input)?;
            let outcome_proof_selectors = Arena::<OutcomeProofSelector>::read(input)?;
            let mut locals_by_symbol = LocalSymbolIndex::default();
            for (handle, statement) in statements.iter() {
                if let Some(local) = statement.as_local_data() {
                    locals_by_symbol.entry_or_default(local.symbol).push(handle);
                }
            }
            Ok(Self {
                assembly_graphs,
                assembly_blocks,
                statements,
                locals_by_symbol: Arc::new(locals_by_symbol),
                expression_handles,
                name_path_members,
                transition_targets,
                transition_patterns,
                outcome_proof_selectors,
            })
        })
    }
}

/// Mutable handle guard for a row in [`StatementTable`]. Reindexes
/// `locals_by_symbol` on drop only if the statement entered, exited, or
/// changed the symbol of a `LocalData` binding.
pub struct StatementMut<'a> {
    table: &'a mut StatementTable,
    handle: StatementHandle,
    old_local_symbol: Option<SymbolHandle>,
}

impl Deref for StatementMut<'_> {
    type Target = StatementNode;

    fn deref(&self) -> &Self::Target {
        self.table.statements.get(self.handle)
    }
}

impl DerefMut for StatementMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.statements.get_mut(self.handle)
    }
}

impl Drop for StatementMut<'_> {
    fn drop(&mut self) {
        let new_local_symbol = self
            .table
            .statements
            .get(self.handle)
            .as_local_data()
            .map(|local| local.symbol);
        if self.old_local_symbol != new_local_symbol {
            self.table.reindex_local_symbol_change(
                self.handle,
                self.old_local_symbol,
                new_local_symbol,
            );
        }
    }
}

impl StatementTable {
    pub(crate) fn finish_output_page(&mut self) {
        // Calls can acquire source applications after body completion;
        // keep that rewrite separate without splitting their children.
        self.statements.finish_append_page();
    }

    pub fn insert_transition_patterns(
        &mut self,
        patterns: impl IntoIterator<Item = TransitionPattern>,
    ) -> HandleSpan<TransitionPattern> {
        self.transition_patterns.insert_many(patterns)
    }

    pub fn transition_patterns(
        &self,
        patterns: HandleSpan<TransitionPattern>,
    ) -> &[TransitionPattern] {
        self.transition_patterns.span_or_empty(patterns)
    }

    pub fn new() -> Self {
        Self {
            assembly_graphs: Arena::new(),
            assembly_blocks: Arena::new(),
            statements: Arena::new(),
            locals_by_symbol: Arc::new(LocalSymbolIndex::default()),
            expression_handles: Arena::new(),
            name_path_members: Arena::new(),
            transition_targets: Arena::new(),
            transition_patterns: Arena::new(),
            outcome_proof_selectors: Arena::new(),
        }
    }

    pub fn reserve(&mut self, statements: usize, transition_targets: usize) {
        self.statements.reserve(statements);
        self.expression_handles.reserve(statements);
        self.transition_targets.reserve(transition_targets);
    }

    pub fn insert(&mut self, statement: StatementNode) -> StatementHandle {
        let local_symbol = statement.as_local_data().map(|local| local.symbol);
        let handle = self.statements.append(statement);
        if let Some(symbol) = local_symbol {
            insert_handle_ordered(
                Arc::make_mut(&mut self.locals_by_symbol).entry_or_default(symbol),
                handle,
            );
        }
        handle
    }

    pub fn insert_statements(
        &mut self,
        statements: impl IntoIterator<Item = StatementNode>,
    ) -> HandleSpan<StatementNode> {
        let span = self.statements.insert_many(statements);
        self.record_local_span(span);
        span
    }

    pub fn push_statement(
        &mut self,
        span: &mut HandleSpan<StatementNode>,
        statement: StatementNode,
    ) -> StatementHandle {
        let old_span = *span;
        let local_symbol = statement.as_local_data().map(|local| local.symbol);
        let handle = self.statements.append_to_span(span, statement);
        if span.start() == old_span.start() {
            if let Some(symbol) = local_symbol {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.locals_by_symbol).entry_or_default(symbol),
                    handle,
                );
            }
        } else {
            self.record_local_span(*span);
        }
        handle
    }

    crate::source_state::span_columns! {
        expression_handles(ExpressionHandle)
            reserve reserve_expression_handles("expression handle span count overflow")
            set set_expression_handle_at_offset
            push push_expression_handle;
    }

    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expression_handles.insert_many(expressions)
    }

    pub fn push_name_path_member(&mut self, span: &mut HandleSpan<Identifier>, member: Identifier) {
        self.name_path_members.append_to_span(span, member);
    }

    pub fn insert_transition_target(
        &mut self,
        target: TransitionTargetNode,
    ) -> TransitionTargetHandle {
        self.transition_targets.insert(target)
    }

    pub fn insert_outcome_proof_selectors(
        &mut self,
        selectors: impl IntoIterator<Item = OutcomeProofSelector>,
    ) -> HandleSpan<OutcomeProofSelector> {
        self.outcome_proof_selectors.insert_many(selectors)
    }

    pub fn outcome_proof_selectors(
        &self,
        span: HandleSpan<OutcomeProofSelector>,
    ) -> &[OutcomeProofSelector] {
        self.outcome_proof_selectors.span_or_empty(span)
    }

    pub(crate) fn copy_transition_target_deep_from(
        &mut self,
        source: &StatementTable,
        source_expressions: &crate::source_state::expression::ExpressionTable,
        target_expressions: &mut crate::source_state::expression::ExpressionTable,
        target: TransitionTargetHandle,
    ) -> TransitionTargetHandle {
        if !target.is_valid() {
            return TransitionTargetHandle::invalid();
        }
        let target = match source.transition_target(target) {
            TransitionTargetNode::Named {
                path,
                static_machine_parameter,
                arguments,
                evidence_arguments,
                source_span,
                authored_call_selection,
                operational_acknowledgement,
            } => {
                let members = self
                    .name_path_members
                    .insert_many(source.name_path_members(path.members).iter().cloned());
                let arguments = self.expression_handles.insert_many(
                    source
                        .expression_handles(*arguments)
                        .iter()
                        .map(|argument| {
                            target_expressions.copy_from(source_expressions, *argument)
                        }),
                );
                TransitionTargetNode::Named {
                    static_machine_parameter: *static_machine_parameter,
                    path: TableNamePath {
                        unresolved_name: path.unresolved_name,
                        members,
                        receiver_symbol: path.receiver_symbol,
                        head_symbol: path.head_symbol,
                        symbol: path.symbol,
                    },
                    arguments,
                    evidence_arguments: evidence_arguments.clone(),
                    source_span: *source_span,
                    authored_call_selection: *authored_call_selection,
                    operational_acknowledgement: *operational_acknowledgement,
                }
            }
            TransitionTargetNode::Value(value) => TransitionTargetNode::Value(
                target_expressions.copy_from(source_expressions, *value),
            ),
            TransitionTargetNode::Terminal => TransitionTargetNode::Terminal,
        };
        self.insert_transition_target(target)
    }

    pub(crate) fn remap_transition_target_symbols<'scope>(
        &mut self,
        target: TransitionTargetHandle,
        expressions: &mut crate::source_state::expression::ExpressionTable,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        let symbols = symbols.into();
        if !target.is_valid() {
            return;
        }
        let snapshot = self.transition_target(target).clone();
        match snapshot {
            TransitionTargetNode::Named {
                path, arguments, ..
            } => {
                for argument in self.expression_handles(arguments).to_vec() {
                    expressions.remap_symbols_in(argument, symbols);
                }
                let TransitionTargetNode::Named { path: current, .. } =
                    self.transition_targets.get_mut(target)
                else {
                    unreachable!();
                };
                current.receiver_symbol = remapped(path.receiver_symbol, symbols);
                current.head_symbol = remapped(path.head_symbol, symbols);
                current.symbol = remapped(path.symbol, symbols);
            }
            TransitionTargetNode::Value(value) => {
                expressions.remap_symbols_in(value, symbols);
            }
            TransitionTargetNode::Terminal => {}
        }
    }

    pub fn statement_is_valid(&self, handle: StatementHandle) -> bool {
        self.statements.is_valid(handle)
    }

    pub fn statement(&self, handle: StatementHandle) -> &StatementNode {
        self.statements.get(handle)
    }

    pub fn statement_mut(&mut self, handle: StatementHandle) -> StatementMut<'_> {
        let old_local_symbol = self
            .statements
            .get(handle)
            .as_local_data()
            .map(|local| local.symbol);
        StatementMut {
            table: self,
            handle,
            old_local_symbol,
        }
    }

    /// Call payload edits retain binder coordinates and variants, while
    /// advancing the ordinary statement-record freshness stamp.
    pub fn call_mut(&mut self, handle: StatementHandle) -> Option<&mut TableCall> {
        if !self.statements.is_valid(handle) || self.statements.get(handle).as_call().is_none() {
            return None;
        }
        let StatementNode::Call(call) = self.statements.get_mut(handle) else {
            unreachable!("validated call variant")
        };
        Some(call)
    }

    pub(crate) fn local_handles_for_symbol(&self, symbol: SymbolHandle) -> &[StatementHandle] {
        self.locals_by_symbol.get(symbol).unwrap_or(&[])
    }

    pub(crate) fn is_single_page_prefix_valid(&self, generation: u32, max_end: u32) -> bool {
        max_end == 0
            || self
                .statements
                .span(HandleSpan::from_parts(
                    Handle::from_parts(1, generation),
                    max_end,
                ))
                .is_some()
    }

    fn record_local_span(&mut self, span: HandleSpan<StatementNode>) {
        if span.is_empty() {
            return;
        }
        let statements = self.statements.span_or_empty(span);
        if !statements
            .iter()
            .any(|statement| statement.as_local_data().is_some())
        {
            return;
        }
        let map = Arc::make_mut(&mut self.locals_by_symbol);
        for (offset, statement) in statements.iter().enumerate() {
            if let Some(local) = statement.as_local_data() {
                insert_handle_ordered(
                    map.entry_or_default(local.symbol),
                    span.handle_at(offset as u32),
                );
            }
        }
    }

    fn reindex_local_symbol_change(
        &mut self,
        handle: StatementHandle,
        old_symbol: Option<SymbolHandle>,
        new_symbol: Option<SymbolHandle>,
    ) {
        let map = Arc::make_mut(&mut self.locals_by_symbol);
        if let Some(old_symbol) = old_symbol
            && let Some(rows) = map.get_mut(old_symbol)
        {
            rows.retain(|&existing| existing != handle);
        }
        if let Some(new_symbol) = new_symbol {
            insert_handle_ordered(map.entry_or_default(new_symbol), handle);
        }
    }

    #[inline]
    pub fn statements(&self, span: HandleSpan<StatementNode>) -> &[StatementNode] {
        self.statements.span_or_empty(span)
    }

    pub(crate) fn checked_statements(
        &self,
        span: HandleSpan<StatementNode>,
    ) -> Option<&[StatementNode]> {
        self.statements.span(span)
    }

    pub fn iter_statements(
        &self,
        span: HandleSpan<StatementNode>,
    ) -> impl Iterator<Item = (StatementHandle, &StatementNode)> {
        span.handles()
            .map(|handle| (handle, self.statements.get(handle)))
    }

    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expression_handles.span_or_empty(span)
    }

    pub fn name_path_members(&self, span: HandleSpan<Identifier>) -> &[Identifier] {
        self.name_path_members.span_or_empty(span)
    }

    pub fn transition_target(&self, handle: TransitionTargetHandle) -> &TransitionTargetNode {
        self.transition_targets.get(handle)
    }

    pub fn transition_target_mut(
        &mut self,
        handle: TransitionTargetHandle,
    ) -> &mut TransitionTargetNode {
        self.transition_targets.get_mut(handle)
    }

    pub fn transition_target_is_valid(&self, handle: TransitionTargetHandle) -> bool {
        self.transition_targets.is_valid(handle)
    }

    pub fn statement_count(&self) -> usize {
        self.statements.len()
    }

    /// Identifies the statement records read by declaration lookup. Operand
    /// lists and transition payloads do not change a local's symbol or type.
    #[cfg(test)]
    pub(crate) fn declaration_revision(&self) -> u64 {
        self.statements.revision()
    }

    pub fn transition_targets(
        &self,
        span: HandleSpan<StatementNode>,
    ) -> impl Iterator<Item = TransitionTargetHandle> + '_ {
        self.statements(span)
            .iter()
            .filter_map(StatementNode::as_transition)
            .flat_map(TableTransition::targets)
    }

    pub fn transition_target_count(&self) -> usize {
        self.transition_targets.len()
    }
}

impl Default for StatementTable {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod declaration_revision_tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StatementRootRole {
    CallCallee,
    AssemblyFact,
    AssignmentTarget,
    AssignmentValue,
    CallArgument,
    Expression,
    LocalInitializer,
    TransitionGuard,
    TransitionArgument,
    TransitionValue,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum StatementNode {
    Assembly(AssemblyControlPoint),
    AssemblyFact(TableAssemblyFact),
    Assignment(TableAssignment),
    Call(Box<TableCall>),
    Expression(ExpressionHandle),
    Evaluate {
        expression: ExpressionHandle,
        discards_result: bool,
    },
    LocalData(TableLocalData),
    Transition(TableTransition),
}

impl StatementNode {
    pub fn as_call(&self) -> Option<&TableCall> {
        let StatementNode::Call(call) = self else {
            return None;
        };
        Some(call.as_ref())
    }

    pub fn as_expression(&self) -> Option<&ExpressionHandle> {
        let (StatementNode::Expression(expression) | StatementNode::Evaluate { expression, .. }) =
            self
        else {
            return None;
        };
        Some(expression)
    }

    pub fn as_local_data(&self) -> Option<&TableLocalData> {
        let StatementNode::LocalData(local) = self else {
            return None;
        };
        Some(local)
    }

    pub fn as_transition(&self) -> Option<&TableTransition> {
        let StatementNode::Transition(transition) = self else {
            return None;
        };
        Some(transition)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableAssemblyFact {
    pub kind: AssemblyFactKind,
    pub fact: Handle<crate::source_state::domain::ProofFact>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyFactKind {
    Requires,
    Ensures,
    /// The register a cyclic `asm machine` block ranks its loop by; the
    /// fact names a value, not a proposition.
    Ranks,
}

impl Default for StatementNode {
    fn default() -> Self {
        Self::Expression(ExpressionHandle::invalid())
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableAssignment {
    pub target: ExpressionHandle,
    pub value: ExpressionHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableCall {
    pub runtime_call: Option<crate::source_state::callable_values::RuntimeCallBinding>,
    pub unresolved_name: crate::source_symbols::UnresolvedName,
    pub installed_interrupt_operation:
        Option<Box<crate::source_state::expression::InstalledInterruptOperationRequest>>,
    pub authored_machine_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub receiver_root_symbol: SymbolHandle,
    pub receiver_symbol: SymbolHandle,
    pub target_symbol: SymbolHandle,
    pub static_machine_parameter: SymbolHandle,
    pub receiver: HandleSpan<Identifier>,
    pub target: Identifier,
    pub static_requirement_dispatch: Option<crate::source_state::StaticRequirementDispatch>,
    pub machine_arguments: Box<[crate::source_state::expression::StaticMachineArgument]>,
    pub arguments: HandleSpan<ExpressionHandle>,
    pub evidence_arguments: Box<[Identifier]>,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
    pub discards_result: bool,
    pub source_span: SourceSpan,
    pub authored_call_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub reflected_field_origin: Option<Box<ReflectedFieldCallOrigin>>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ReflectedFieldCallOrigin {
    pub query: StatementHandle,
    pub callback: crate::source_state::expression::StaticMachineArgument,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableLocalData {
    pub role: language_core::LocalBindingRole,
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub type_reference: crate::source_state::types::TypeReferenceHandle,
    pub initial_value: ExpressionHandle,
    pub is_mutable: bool,
    pub type_is_inferred: bool,
    pub is_operand_capture: bool,
    pub relevance: language_core::BindingRelevance,
    pub reflected_query_origin: Option<StatementHandle>,
    /// A record pattern's roster (`let { a, b as _ } = subject;`):
    /// one row per field the author named, in authored order, bound
    /// or waived. Typed preparation gives each row the symbol of the
    /// subject's field it names; a row that names none stays without
    /// one. Empty unless `role` is `RecordPattern`.
    pub pattern_fields: HandleSpan<crate::source_state::expression::TableMatchField>,
    /// The data declaration the roster was resolved against: the
    /// subject's declared record type. Invalid until typed
    /// preparation resolves the subject, and when it cannot.
    pub pattern_subject: SymbolHandle,
}

impl TableLocalData {
    pub fn ordinary_value_initializer(&self) -> Option<ExpressionHandle> {
        (self.role.has_ordinary_initializer() && self.initial_value.is_valid())
            .then_some(self.initial_value)
    }
}

impl Default for TableLocalData {
    fn default() -> Self {
        Self {
            role: language_core::LocalBindingRole::Value,
            symbol: SymbolHandle::invalid(),
            name: Identifier::default(),
            type_reference: crate::source_state::types::TypeReferenceHandle::invalid(),
            initial_value: ExpressionHandle::invalid(),
            is_mutable: false,
            type_is_inferred: false,
            is_operand_capture: false,
            relevance: language_core::BindingRelevance::Relevant,
            reflected_query_origin: None,
            pattern_fields: HandleSpan::empty(),
            pattern_subject: SymbolHandle::invalid(),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TransitionPattern {
    pub is_structural: bool,
    pub subject: ExpressionHandle,
    pub pattern: crate::source_state::expression::TableDestructurePattern,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableTransition {
    /// The combined guard tests the matched components before an authored row guard.
    pub has_row_guard: bool,
    pub patterns: HandleSpan<TransitionPattern>,
    pub target: TransitionTargetHandle,
    pub continuation: TransitionTargetHandle,
    pub guard: TransitionGuardNode,
    pub proof_selectors: HandleSpan<OutcomeProofSelector>,
    pub exit: TransitionExit,
    /// Number of subjects in the authored dispatch, including wildcard components.
    pub subject_count: u32,
    /// The last arm owes coverage on every remaining arrival.
    pub ends_dispatch: bool,
    pub source_span: SourceSpan,
}

impl TableTransition {
    pub fn targets(&self) -> impl Iterator<Item = TransitionTargetHandle> + use<> {
        [self.target, self.continuation]
            .into_iter()
            .filter(|handle| handle.is_valid())
    }
}

impl Default for TableTransition {
    fn default() -> Self {
        Self {
            has_row_guard: false,
            patterns: HandleSpan::empty(),
            target: TransitionTargetHandle::invalid(),
            continuation: TransitionTargetHandle::invalid(),
            guard: TransitionGuardNode::Always,
            proof_selectors: HandleSpan::empty(),
            exit: TransitionExit::Ordinary,
            subject_count: 0,
            ends_dispatch: false,
            source_span: Default::default(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OutcomeProofSelector {
    pub output_field: Identifier,
    pub binding: Identifier,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum TransitionExit {
    #[default]
    Ordinary,
    Crash(crate::source_state::signature::CrashCause),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TransitionGuardNode {
    Always,
    When(ExpressionHandle),
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum TransitionTargetNode {
    Named {
        operational_acknowledgement: language_core::CallOperationalAcknowledgement,
        path: TableNamePath,
        static_machine_parameter: SymbolHandle,
        arguments: HandleSpan<ExpressionHandle>,
        evidence_arguments: Box<[Identifier]>,
        source_span: SourceSpan,
        authored_call_selection:
            Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    },
    Value(ExpressionHandle),
    #[default]
    Terminal,
}

pub type TableNamePath = crate::source_symbols::StatementNameResolution<Identifier>;
