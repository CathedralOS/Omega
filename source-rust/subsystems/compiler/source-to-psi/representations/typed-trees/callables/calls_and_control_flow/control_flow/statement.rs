use crate::source_state::name::Identifier;
use crate::source_state::remapped;
use arena::{Handle, HandleSpan, RetainedArena as Arena};
use source_text::SourceSpan;
use symbols::SymbolHandle;
pub(crate) mod assembly;
pub(crate) mod payloads;
use crate::source_state::expression::ExpressionHandle;
pub use assembly::{AssemblyBlock, AssemblyControlFlow, AssemblyControlPoint, AssemblyExit};

pub type StatementHandle = Handle<StatementNode>;

pub type TransitionTargetHandle = Handle<TransitionTargetNode>;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StatementTable {
    assembly_graphs: Arena<AssemblyControlFlow>,
    assembly_blocks: Arena<AssemblyBlock>,
    statements: Arena<StatementNode>,
    #[record(skip)]
    binding_identity: std::sync::Arc<()>,
    expression_handles: Arena<ExpressionHandle>,
    name_path_members: Arena<Identifier>,
    transition_targets: Arena<TransitionTargetNode>,
    transition_patterns: Arena<TransitionPattern>,
    outcome_proof_selectors: Arena<OutcomeProofSelector>,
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
            binding_identity: Default::default(),
            expression_handles: Arena::new(),
            name_path_members: Arena::new(),
            transition_targets: Arena::new(),
            transition_patterns: Arena::new(),
            outcome_proof_selectors: Arena::new(),
        }
    }

    pub fn insert(&mut self, statement: StatementNode) -> StatementHandle {
        self.binding_statements_mut().append(statement)
    }

    pub fn insert_statements(
        &mut self,
        statements: impl IntoIterator<Item = StatementNode>,
    ) -> HandleSpan<StatementNode> {
        self.binding_statements_mut().insert_many(statements)
    }

    pub fn push_statement(
        &mut self,
        span: &mut HandleSpan<StatementNode>,
        statement: StatementNode,
    ) -> StatementHandle {
        self.binding_statements_mut()
            .append_to_span(span, statement)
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

    pub fn statement_mut(&mut self, handle: StatementHandle) -> &mut StatementNode {
        self.binding_statements_mut().get_mut(handle)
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

    fn binding_statements_mut(&mut self) -> &mut Arena<StatementNode> {
        // Cached keys and snapshots retain the old token. General
        // writes may replace a binder or variant; unobserved writes
        // need no allocation until one of those keys observes it.
        std::sync::Arc::make_mut(&mut self.binding_identity);
        &mut self.statements
    }

    pub(crate) fn binding_storage_identity(&self) -> std::sync::Arc<()> {
        self.binding_identity.clone()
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

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableNamePath {
    pub unresolved_name: crate::source_symbols::UnresolvedName,
    pub receiver_symbol: SymbolHandle,
    pub members: HandleSpan<Identifier>,
    pub head_symbol: SymbolHandle,
    pub symbol: SymbolHandle,
}
