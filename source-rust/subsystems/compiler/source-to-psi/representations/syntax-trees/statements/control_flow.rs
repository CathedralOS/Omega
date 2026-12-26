// Support module defining `StatementTable`, `StatementNode`, dispatches, transitions, and proof selectors.

use crate::assembly::AssemblyTable;
pub use crate::assembly::{
    AssemblyBlock, AssemblyControlFlow, AssemblyExit, AssemblyInstruction, AssemblyOperands,
    AuthoredAssembly, AuthoredAssemblyBlock,
};
use crate::expression::ExpressionHandle;
use crate::identifier::Identifier;
use crate::paged_roster::paged_roster;
use arena::{ArenaSpanInserter, Handle, HandleSpan};
use source_text::SourceSpan;

pub type StatementHandle = Handle<StatementNode>;

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct RootBinding {
    pub receiver: ExpressionHandle, // Explicit `Build` receiver argument passed to `Build::bind`.
    pub slot: std::sync::Arc<[Identifier]>, // Target root-slot path segments.
    pub implementation: std::sync::Arc<[Identifier]>, // Non-empty when the implementation operand is a path; empty for non-name expressions.
    pub implementation_operand: ExpressionHandle, // Valid for bare non-`self` identifiers or non-name expressions; invalid for qualified paths.
    pub source_span: SourceSpan,
}
pub type TransitionTargetHandle = Handle<TransitionTargetNode>;

paged_roster! {
    pub struct StatementTable => pub(crate) StatementTableAppendCheckpoint {
        arena statements: StatementNode,
        arena expression_handles: ExpressionHandle,
        arena transition_targets: TransitionTargetNode,
        arena transition_patterns: TransitionPattern,
        arena dispatches: TableDispatch,
        arena transitions: TableTransition,
        arena local_datas: TableLocalData,
        arena root_bindings: RootBinding,
        arena outcome_proof_selectors: TableOutcomeProofSelector,
        arena proof_output_selectors: TableProofOutputSelector,
        arena block_statements: StatementHandle,
        roster assembly: AssemblyTable => crate::assembly::AssemblyTableAppendCheckpoint,
    }
}

impl StatementTable {
    /// The statements of one block value, in authored order.
    #[inline]
    pub fn insert_block_statements(
        &mut self,
        statements: impl IntoIterator<Item = StatementHandle>,
    ) -> HandleSpan<StatementHandle> {
        self.block_statements.insert_many(statements)
    }

    pub(crate) fn set_block_statement(
        &mut self,
        slot: Handle<StatementHandle>,
        statement: StatementHandle,
    ) {
        *self.block_statements.get_mut(slot) = statement;
    }

    #[inline]
    pub fn block_statements(&self, span: HandleSpan<StatementHandle>) -> &[StatementHandle] {
        self.block_statements.span_or_empty(span)
    }

    pub fn insert_dispatch(&mut self, dispatch: TableDispatch) -> Handle<TableDispatch> {
        self.dispatches.insert(dispatch)
    }

    pub fn dispatch(&self, handle: Handle<TableDispatch>) -> &TableDispatch {
        self.dispatches.get(handle)
    }

    pub fn dispatch_arm_mut(
        &mut self,
        dispatch: Handle<TableDispatch>,
        index: usize,
    ) -> &mut DispatchArm {
        let arms = &mut self.dispatches.get_mut(dispatch).arms;
        if std::sync::Arc::get_mut(arms).is_none() {
            *arms = std::sync::Arc::from(arms.to_vec());
        }
        &mut std::sync::Arc::get_mut(arms).expect("uniquely owned dispatch arms")[index]
    }

    pub fn has_dispatches(&self) -> bool {
        !self.dispatches.is_empty()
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

    pub fn transition_pattern_mut(
        &mut self,
        handle: Handle<TransitionPattern>,
    ) -> &mut TransitionPattern {
        self.transition_patterns.get_mut(handle)
    }

    pub fn new() -> Self {
        Self::new_with_generation(1)
    }

    pub(crate) fn reserve_for_source_bytes(&mut self, source_bytes: usize) {
        let statements = source_bytes / 112;
        self.statements.reserve(statements);
        self.block_statements.reserve(statements);
        self.local_datas.reserve(source_bytes / 224);
        self.transitions.reserve(source_bytes / 224);
        if source_bytes >= 8192 {
            self.dispatches.reserve(source_bytes / 1024);
            self.transition_targets.reserve(source_bytes / 512);
            self.transition_patterns.reserve(source_bytes / 512);
        }
    }

    #[inline]
    pub fn insert(&mut self, statement: StatementNode) -> StatementHandle {
        self.statements.append(statement)
    }

    #[inline]
    pub fn insert_transition(&mut self, transition: TableTransition) -> Handle<TableTransition> {
        self.transitions.insert(transition)
    }

    #[inline]
    pub fn insert_transition_statement(&mut self, transition: TableTransition) -> StatementHandle {
        let handle = self.transitions.insert(transition);
        self.statements.append(StatementNode::Transition(handle))
    }

    #[inline]
    pub fn transition(&self, handle: Handle<TableTransition>) -> &TableTransition {
        self.transitions.get(handle)
    }

    #[inline]
    pub fn insert_local_data(&mut self, local_data: TableLocalData) -> Handle<TableLocalData> {
        self.local_datas.insert(local_data)
    }

    #[inline]
    pub fn insert_local_data_statement(&mut self, local_data: TableLocalData) -> StatementHandle {
        let handle = self.local_datas.insert(local_data);
        self.statements.append(StatementNode::LocalData(handle))
    }

    #[inline]
    pub fn local_data(&self, handle: Handle<TableLocalData>) -> &TableLocalData {
        self.local_datas.get(handle)
    }

    #[inline]
    pub fn insert_root_binding(&mut self, binding: RootBinding) -> Handle<RootBinding> {
        self.root_bindings.insert(binding)
    }

    #[inline]
    pub fn insert_root_binding_statement(&mut self, binding: RootBinding) -> StatementHandle {
        let handle = self.root_bindings.insert(binding);
        self.statements.append(StatementNode::RootBinding(handle))
    }

    #[inline]
    pub fn root_binding(&self, handle: Handle<RootBinding>) -> &RootBinding {
        self.root_bindings.get(handle)
    }

    pub fn insert_authored_assembly(
        &mut self,
        graph: AuthoredAssembly,
    ) -> Handle<AuthoredAssembly> {
        self.assembly.insert_authored(graph)
    }
    pub fn authored_assembly(&self, handle: Handle<AuthoredAssembly>) -> &AuthoredAssembly {
        self.assembly.authored(handle)
    }
    pub fn has_authored_assemblies(&self) -> bool {
        self.assembly.has_authored()
    }

    pub fn insert_assembly(&mut self, graph: AssemblyControlFlow) -> Handle<AssemblyControlFlow> {
        self.assembly.insert_graph(graph)
    }

    pub fn assembly(&self, handle: Handle<AssemblyControlFlow>) -> &AssemblyControlFlow {
        self.assembly.graph(handle)
    }

    pub fn insert_assembly_blocks(
        &mut self,
        blocks: impl IntoIterator<Item = AssemblyBlock>,
    ) -> HandleSpan<AssemblyBlock> {
        self.assembly.insert_blocks(blocks)
    }

    pub fn assembly_blocks(&self, span: HandleSpan<AssemblyBlock>) -> &[AssemblyBlock] {
        self.assembly.blocks(span)
    }

    pub fn insert_assembly_instructions(
        &mut self,
        instructions: impl IntoIterator<Item = StatementHandle>,
    ) -> HandleSpan<StatementHandle> {
        self.assembly.insert_instructions(instructions)
    }

    pub fn assembly_instructions(&self, span: HandleSpan<StatementHandle>) -> &[StatementHandle] {
        self.assembly.instructions(span)
    }

    pub fn insert_assembly_expressions(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.assembly.insert_expressions(expressions)
    }

    pub fn assembly_expressions(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.assembly.expressions(span)
    }

    #[inline]
    pub fn append_expression_handle(
        &mut self,
        expression: ExpressionHandle,
    ) -> Handle<ExpressionHandle> {
        self.expression_handles.append(expression)
    }

    #[inline]
    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expression_handles.insert_many(expressions)
    }

    pub(crate) fn expression_handle(&self, slot: Handle<ExpressionHandle>) -> ExpressionHandle {
        *self.expression_handles.get(slot)
    }

    pub(crate) fn set_expression_handle(
        &mut self,
        slot: Handle<ExpressionHandle>,
        expression: ExpressionHandle,
    ) {
        *self.expression_handles.get_mut(slot) = expression;
    }

    pub fn insert_transition_target(
        &mut self,
        target: TransitionTargetNode,
    ) -> TransitionTargetHandle {
        self.transition_targets.insert(target)
    }

    pub fn insert_proof_output_selector(
        &mut self,
        selector: TableProofOutputSelector,
    ) -> Handle<TableProofOutputSelector> {
        self.proof_output_selectors.insert(selector)
    }

    pub(crate) fn insert_proof_output_selectors(
        &mut self,
        selectors: impl IntoIterator<Item = TableProofOutputSelector>,
    ) -> HandleSpan<TableProofOutputSelector> {
        self.proof_output_selectors.insert_many(selectors)
    }

    pub fn proof_output_selectors(
        &self,
        bindings: HandleSpan<TableProofOutputSelector>,
    ) -> &[TableProofOutputSelector] {
        self.proof_output_selectors.span_or_empty(bindings)
    }

    pub fn insert_outcome_proof_selectors(
        &mut self,
        selectors: impl IntoIterator<Item = TableOutcomeProofSelector>,
    ) -> HandleSpan<TableOutcomeProofSelector> {
        self.outcome_proof_selectors.insert_many(selectors)
    }

    /// Expose only this arm's rows while parsing. A refused suffix
    /// leaves the previous arms and their spans intact.
    pub fn try_insert_outcome_proof_selectors<E>(
        &mut self,
        write: impl FnOnce(&mut ArenaSpanInserter<'_, TableOutcomeProofSelector>) -> Result<(), E>,
    ) -> Result<HandleSpan<TableOutcomeProofSelector>, E> {
        self.outcome_proof_selectors.try_insert_many_with(write)
    }

    pub fn outcome_proof_selectors(
        &self,
        span: HandleSpan<TableOutcomeProofSelector>,
    ) -> &[TableOutcomeProofSelector] {
        self.outcome_proof_selectors.span_or_empty(span)
    }

    pub fn replace_statement(&mut self, handle: StatementHandle, statement: StatementNode) {
        *self.statements.get_mut(handle) = statement;
    }

    #[inline]
    pub fn statement(&self, handle: StatementHandle) -> &StatementNode {
        self.statements.get(handle)
    }

    #[inline]
    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expression_handles.span_or_empty(span)
    }

    pub fn transition_target(&self, handle: TransitionTargetHandle) -> &TransitionTargetNode {
        self.transition_targets.get(handle)
    }

    pub fn set_transition_target_expression(
        &mut self,
        handle: TransitionTargetHandle,
        expression: ExpressionHandle,
    ) {
        match self.transition_targets.get_mut(handle) {
            TransitionTargetNode::Value(value) | TransitionTargetNode::Named(value) => {
                *value = expression
            }
            TransitionTargetNode::Terminal => unreachable!("terminal targets have no expression"),
        }
    }

    pub fn statement_count(&self) -> usize {
        self.statements.len()
    }

    pub fn dense_statement_index(&self) -> crate::DenseHandleIndex<StatementNode> {
        crate::DenseHandleIndex::from_arena(&self.statements)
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

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum StatementNode {
    Assembly(Handle<AssemblyControlFlow>),
    RootBinding(Handle<RootBinding>),
    AssemblyFact(TableAssemblyFact),
    Assignment(TableAssignment),
    Call(TableCall),
    ProofOutputBindingStatement(TableProofOutputBindingStatement),
    Expression(ExpressionHandle),
    LocalData(Handle<TableLocalData>),
    Transition(Handle<TableTransition>),
    Dispatch(Handle<TableDispatch>),
    AuthoredAssembly(Handle<AuthoredAssembly>),
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableProofOutputBindingStatement {
    pub bindings: HandleSpan<TableProofOutputSelector>,
    pub call: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableProofOutputSelector {
    pub output_field: Identifier,
    pub binding: Identifier,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableOutcomeProofSelector {
    pub output_field: Identifier,
    pub binding: Identifier,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableAssemblyFact {
    pub kind: AssemblyFactKind,
    pub expression: ExpressionHandle,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, record_storage::Record, syntax_trees_derive::SyntaxRelocate,
)]
pub enum AssemblyFactKind {
    Requires,
    Ensures,
}

impl Default for StatementNode {
    fn default() -> Self {
        Self::Expression(ExpressionHandle::invalid())
    }
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableAssignment {
    pub target: ExpressionHandle,
    pub value: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableCall {
    pub expression: ExpressionHandle,
    pub discards_result: bool,
}

impl TableCall {
    pub fn call<'a>(
        &self,
        syntax: &'a crate::SyntaxTrees,
    ) -> &'a crate::expression::TableCallExpression {
        syntax.expressions.call(self.expression)
    }
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableLocalData {
    pub role: language_core::LocalBindingRole,
    pub name: Identifier,
    pub type_reference: crate::types::TypeReferenceHandle, // Invalid when the type annotation was omitted.
    pub initial_value: ExpressionHandle, // Invalid when no initializer expression was authored.
    pub is_mutable: bool,
    pub relevance: language_core::BindingRelevance,
    /// The fields a record pattern names, in authored order, each
    /// bound or waived. Empty on every local that is not a
    /// `LocalBindingRole::RecordPattern` marker.
    pub pattern_fields: HandleSpan<crate::expression::TableMatchField>,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TransitionPattern {
    pub is_structural: bool,
    pub subject: ExpressionHandle,
    pub capture: Handle<crate::expression::MatchSubjectCapture>,
    pub pattern: crate::expression::TableDestructurePattern,
}

/// A single authored dispatch. Each patterned arm has one slot per subject;
/// wildcards keep their position. A bare `_` or subjectless guard has no slots.
#[derive(
    Debug,
    Clone,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableDispatch {
    pub subjects_span: Option<SourceSpan>, // Span of the subject tuple/header; `None` for subjectless guard dispatches.
    pub subjects: HandleSpan<ExpressionHandle>, // Empty for subjectless guard dispatches.
    pub arms: std::sync::Arc<[DispatchArm]>,
    pub source_span: SourceSpan,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct DispatchPattern {
    pub pattern: crate::expression::MatchPattern,
    /// A destructuring binder may refer to this subject from its guard or target.
    pub capture: Handle<crate::expression::MatchSubjectCapture>,
}

impl crate::SyntaxTreeTables {
    /// A dispatch owns its subject slots. All binding arms in a column share
    /// one capture, but value and wildcard patterns carry invalid handles.
    pub fn set_dispatch_subject(
        &mut self,
        dispatch: Handle<TableDispatch>,
        offset: u32,
        subject: ExpressionHandle,
    ) {
        let row = self.statements.dispatch(dispatch);
        let slot = row.subjects.handle_at(offset);
        let capture = row
            .arms
            .iter()
            .filter_map(|arm| arm.patterns.get(offset as usize))
            .map(|pattern| pattern.capture)
            .find(|capture| capture.is_valid());
        self.statements.set_expression_handle(slot, subject);
        // Keep the shared `MatchSubjectCapture` in lockstep with the dispatch slot
        // so destructuring binders read the rewritten subject expression.
        if let Some(capture) = capture {
            self.expressions.set_transition_subject(capture, subject);
        }
    }
}

impl TableDispatch {
    /// Visit each source expression of the dispatch once at its authored position.
    pub fn visit_operands(
        &self,
        trees: &crate::SyntaxTrees,
        mut visit: impl FnMut(ExpressionHandle),
    ) {
        for &subject in trees.statements.expression_handles(self.subjects) {
            visit(subject);
        }
        for arm in self.arms.iter() {
            for slot in arm.patterns.iter() {
                match slot.pattern {
                    crate::expression::MatchPattern::Wildcard => {}
                    crate::expression::MatchPattern::Value(value) => visit(value),
                    crate::expression::MatchPattern::Destructure(pattern) => {
                        visit(pattern.head);
                        for field in trees.expressions.match_fields(pattern.fields) {
                            if let crate::expression::MatchFieldAction::Equal(value) = field.action
                            {
                                visit(value);
                            }
                        }
                        if pattern.guard.is_valid() {
                            visit(pattern.guard);
                        }
                    }
                }
            }
            if let TransitionGuardNode::When(guard) = arm.guard {
                visit(guard);
            }
            if let Some(value) = trees.statements.transition_target(arm.target).expression() {
                visit(value);
            }
        }
    }
}

#[derive(
    Debug, Clone, PartialEq, Eq, syntax_trees_derive::SyntaxRelocate, record_storage::Record,
)]
pub struct DispatchArm {
    pub patterns: std::sync::Arc<[DispatchPattern]>,
    pub guard: TransitionGuardNode,
    pub target: TransitionTargetHandle,
    pub source_span: SourceSpan,
}

impl DispatchPattern {
    pub fn proof_selectors(&self) -> HandleSpan<TableOutcomeProofSelector> {
        match &self.pattern {
            crate::expression::MatchPattern::Destructure(pattern) => pattern.proof_selectors,
            crate::expression::MatchPattern::Value(_)
            | crate::expression::MatchPattern::Wildcard => HandleSpan::empty(),
        }
    }
}

impl DispatchArm {
    pub fn patterns_mut(&mut self) -> &mut [DispatchPattern] {
        if std::sync::Arc::get_mut(&mut self.patterns).is_none() {
            self.patterns = std::sync::Arc::from(self.patterns.to_vec());
        }
        std::sync::Arc::get_mut(&mut self.patterns).expect("uniquely owned dispatch patterns")
    }
    /// Only a single exact result-case pattern can carry proof selectors.
    pub fn proof_selectors(&self) -> HandleSpan<TableOutcomeProofSelector> {
        match self.patterns.as_ref() {
            [pattern] => pattern.proof_selectors(),
            _ => HandleSpan::empty(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableTransition {
    pub patterns: HandleSpan<TransitionPattern>,
    pub target: TransitionTargetHandle,
    pub continuation: TransitionTargetHandle, // Secondary target when a transition carries a continuation; invalid otherwise.
    pub guard: TransitionGuardNode,
    pub proof_selectors: HandleSpan<TableOutcomeProofSelector>,
    pub exit: TransitionExit,
    /// Number of subjects in the authored dispatch, including wildcard components.
    pub subject_count: u32,
    pub ends_dispatch: bool, // `true` on the final arm of a lowered dispatch sequence.
    pub source_span: SourceSpan,
}

impl TableTransition {
    pub fn targets(&self) -> impl Iterator<Item = TransitionTargetHandle> + use<> {
        [self.target, self.continuation]
            .into_iter()
            .filter(|target| target.is_valid())
    }
}

impl Default for TableTransition {
    fn default() -> Self {
        Self {
            patterns: HandleSpan::empty(),
            target: TransitionTargetHandle::invalid(),
            continuation: TransitionTargetHandle::invalid(),
            guard: TransitionGuardNode::Always,
            proof_selectors: HandleSpan::empty(),
            exit: Default::default(),
            subject_count: 0,
            ends_dispatch: true,
            source_span: SourceSpan::default(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    record_storage::Record,
    syntax_trees_derive::SyntaxRelocate,
)]
pub enum TransitionExit {
    #[default]
    Ordinary,
    Crash(crate::item::CrashCause),
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, record_storage::Record, syntax_trees_derive::SyntaxRelocate,
)]
pub enum TransitionGuardNode {
    Always,
    When(ExpressionHandle),
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum TransitionTargetNode {
    Named(ExpressionHandle),
    Value(ExpressionHandle),
    #[default]
    Terminal,
}

impl TransitionTargetNode {
    pub fn expression(&self) -> Option<ExpressionHandle> {
        match self {
            Self::Named(expression) | Self::Value(expression) => Some(*expression),
            Self::Terminal => None,
        }
    }
}

#[cfg(test)]
mod tests;
