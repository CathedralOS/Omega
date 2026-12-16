use crate::source_resolved::expression::{ExpressionHandle, ExpressionSource};
use crate::source_resolved::name::DiagnosticName;
use arena::{Handle, HandleSpan, RetainedArena, RetainedArena as Arena};
use source_text::SourceSpan;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

pub type StatementHandle = Handle<StatementNode>;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct RootBinding {
    pub receiver: crate::source_resolved::expression::ExpressionHandle,
    pub slot: Box<[DiagnosticName]>,
    pub implementation: Box<[DiagnosticName]>,
    pub implementation_operand: crate::source_resolved::expression::ExpressionHandle,
    pub source_span: SourceSpan,
}
pub type TransitionTargetHandle = Handle<TransitionTargetNode>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum AuthoredSelectionStatementStore {
    Statements,
    TransitionTargets,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum Statement {
    Assembly(Handle<AssemblyControlFlow>),
    RootBinding(RootBinding),
    AssemblyFact(AssemblyFact),
    Assignment(Assignment),
    Call(Call),
    ProofOutputBindingStatement(ProofOutputBindingStatement),
    Expression(crate::source_resolved::expression::ExpressionHandle),
    Evaluate {
        expression: crate::source_resolved::expression::ExpressionHandle,
        discards_result: bool,
    },
    LocalData(LocalData),
    Transition(Transition),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AssemblyControlFlow {
    pub target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub primitives: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub scratch: [crate::source_resolved::expression::ExpressionHandle;
        language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT],
    pub blocks: HandleSpan<AssemblyBlock>,
}
impl Default for AssemblyControlFlow {
    fn default() -> Self {
        Self {
            target_requirement: Default::default(),
            primitives: Default::default(),
            scratch: [crate::source_resolved::expression::ExpressionHandle::invalid();
                language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT],
            blocks: Default::default(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct AssemblyBlock {
    pub label: DiagnosticName,
    pub requires: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub ensures: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    /// Empty, or the register `terminates by` ranks this block's loop by.
    pub ranking: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub instructions: HandleSpan<Statement>,
    pub statement_nodes: HandleSpan<StatementNode>,
    pub exit: AssemblyExit,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyExit {
    #[default]
    Fallthrough,
    Adjacent,
    Return,
    PrivilegeExit,
    Jump(Handle<AssemblyBlock>),
    ZeroFlag(Handle<AssemblyBlock>, bool),
    EnclosingTransition,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProofOutputBindingStatement {
    pub machine_symbol: SymbolHandle,
    pub state_symbol: SymbolHandle,
    pub statement_index: usize,
    pub bindings: Box<[ProofOutputSelector]>,
    pub call: crate::source_resolved::expression::ExpressionHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProofOutputSelector {
    pub output_field: DiagnosticName,
    pub binding: DiagnosticName,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OutcomeProofSelector {
    pub output_field: DiagnosticName,
    pub binding: DiagnosticName,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct AssemblyFact {
    pub kind: AssemblyFactKind,
    pub expression: crate::source_resolved::expression::ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyFactKind {
    Requires,
    Ensures,
}

impl Default for Statement {
    fn default() -> Self {
        Self::Expression(Handle::invalid())
    }
}

impl Statement {
    /// Visit each expression the statement evaluates or tests, in
    /// stored order. A block value inside one is a single operand.
    pub fn visit_operands(
        &self,
        expressions: &crate::source_resolved::expression::ExpressionTable,
        mut visit: impl FnMut(crate::source_resolved::expression::ExpressionHandle),
    ) {
        let target = |target: &TransitionTarget, visit: &mut dyn FnMut(_)| match target {
            TransitionTarget::Named(named) => expressions
                .expression_handles(named.arguments)
                .iter()
                .copied()
                .for_each(visit),
            TransitionTarget::Value(value) => visit(*value),
            TransitionTarget::Terminal => {}
        };
        match self {
            Self::Assembly(_) => {}
            Self::RootBinding(binding) => {
                visit(binding.receiver);
                visit(binding.implementation_operand);
            }
            Self::AssemblyFact(fact) => visit(fact.expression),
            Self::Assignment(assignment) => {
                visit(assignment.target);
                visit(assignment.value);
            }
            Self::Call(call) => {
                visit(call.callee);
                expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .copied()
                    .for_each(&mut visit);
            }
            Self::ProofOutputBindingStatement(binding) => visit(binding.call),
            Self::Expression(expression) | Self::Evaluate { expression, .. } => visit(*expression),
            Self::LocalData(local) => visit(local.initial_value),
            Self::Transition(transition) => {
                for pattern in transition.patterns.iter() {
                    visit(pattern.subject);
                }
                if let TransitionGuard::When(guard) = &transition.guard {
                    visit(*guard);
                }
                target(&transition.target, &mut visit);
                if let Some(continuation) = &transition.continuation {
                    target(continuation, &mut visit);
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Assignment {
    pub target: crate::source_resolved::expression::ExpressionHandle,
    pub value: crate::source_resolved::expression::ExpressionHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct EvidenceForwarding {
    pub machine_root_index: usize,
    pub machine_name: DiagnosticName,
    pub state_name: DiagnosticName,
    pub machine_symbol: SymbolHandle,
    pub state_symbol: SymbolHandle,
    pub statement_index: usize,
    pub target: DiagnosticName,
    pub source: DiagnosticName,
    pub source_conformance: Option<SymbolHandle>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct LocalData {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub storage: LocalDataStorage,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct LocalDataStorage {
    pub role: language_core::LocalBindingRole,
    pub type_reference: crate::source_resolved::types::TypeReference,
    pub initial_value: crate::source_resolved::expression::ExpressionHandle,
    pub is_mutable: bool,
    pub type_is_inferred: bool,
    pub is_operand_capture: bool,
    pub relevance: language_core::BindingRelevance,
    /// The fields a record pattern names, each bound or waived;
    /// empty unless `role` is `RecordPattern`.
    pub pattern_fields: HandleSpan<crate::source_resolved::expression::TableMatchField>,
}

deref_to_storage!(LocalData => LocalDataStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Call {
    pub receiver_symbol: SymbolHandle,
    pub target_symbol: SymbolHandle,
    pub target: DiagnosticName,
    pub storage: CallStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CallStorage {
    pub callee: crate::source_resolved::expression::ExpressionHandle,
    pub target_is_static: bool,
    pub unresolved_name: crate::source_symbols::UnresolvedName,
    pub receiver_root_symbol: SymbolHandle,
    pub receiver: HandleSpan<DiagnosticName>,
    pub lifetime_arguments: Box<[DiagnosticName]>,
    pub machine_arguments: Box<[crate::source_resolved::expression::StaticMachineArgument]>,
    pub arguments: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub evidence_arguments: Box<[DiagnosticName]>,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
    pub discards_result: bool,
    pub authored_call_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub authored_static_argument_selections:
        Box<[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId]>,
}

deref_to_storage!(Call => CallStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Transition {
    pub source_guard: Option<TransitionGuard>,
    pub patterns: Box<[TransitionPattern]>,
    pub target: TransitionTarget,
    pub continuation: Option<TransitionTarget>,
    pub guard: TransitionGuard,
    pub proof_selectors: Box<[OutcomeProofSelector]>,
    pub exit: TransitionExit,
    /// Number of subjects in the authored dispatch, including wildcard components.
    pub subject_count: u32,
    /// The last arm owes coverage on every remaining arrival.
    pub ends_dispatch: bool,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum TransitionExit {
    #[default]
    Ordinary,
    Crash(crate::source_resolved::signature::CrashCause),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TransitionGuard {
    Always,
    When(crate::source_resolved::expression::ExpressionHandle),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TransitionTarget {
    Named(NamedTransitionTarget),
    Value(crate::source_resolved::expression::ExpressionHandle),
    Terminal,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct NamedTransitionTarget {
    pub receiver_symbol: SymbolHandle,
    pub head_symbol: SymbolHandle,
    pub symbol: SymbolHandle,
    pub storage: NamedTransitionTargetStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct NamedTransitionTargetStorage {
    /// Name resolution decides whether this call invokes a stored value.
    pub callee: crate::source_resolved::expression::ExpressionHandle,
    pub unresolved_name: crate::source_symbols::UnresolvedName,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
    pub path: HandleSpan<DiagnosticName>,
    pub arguments: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub evidence_arguments: Box<[DiagnosticName]>,
    pub source_span: SourceSpan,
    pub authored_call_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
}

deref_to_storage!(NamedTransitionTarget => NamedTransitionTargetStorage);

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StatementTable {
    nodes: StatementNodeStorage,
    paths: StatementPathStorage,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct StatementNodeStorage {
    statements: RetainedArena<StatementNode>,
    transition_targets: RetainedArena<TransitionTargetNode>,
    transition_patterns: RetainedArena<TransitionPattern>,
    outcome_proof_selectors: RetainedArena<TableOutcomeProofSelector>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
struct StatementPathStorage {
    expression_handles: RetainedArena<crate::source_resolved::expression::ExpressionHandle>,
    name_path_members: RetainedArena<DiagnosticName>,
}

impl StatementTable {
    pub fn insert_transition_patterns(
        &mut self,
        patterns: impl IntoIterator<Item = TransitionPattern>,
    ) -> HandleSpan<TransitionPattern> {
        self.nodes.transition_patterns.insert_many(patterns)
    }

    pub fn transition_patterns(
        &self,
        patterns: HandleSpan<TransitionPattern>,
    ) -> &[TransitionPattern] {
        self.nodes.transition_patterns.span_or_empty(patterns)
    }

    pub fn new() -> Self {
        Self {
            nodes: StatementNodeStorage {
                statements: RetainedArena::new(),
                transition_targets: RetainedArena::new(),
                transition_patterns: RetainedArena::new(),
                outcome_proof_selectors: RetainedArena::new(),
            },
            paths: StatementPathStorage {
                expression_handles: RetainedArena::new(),
                name_path_members: RetainedArena::new(),
            },
        }
    }

    pub fn reserve(&mut self, statements: usize, transition_targets: usize) {
        self.nodes.statements.reserve(statements);
        self.nodes.transition_targets.reserve(transition_targets);
        self.paths.expression_handles.reserve(statements);
    }

    pub fn insert(&mut self, statement: StatementNode) -> StatementHandle {
        self.nodes.statements.append(statement)
    }

    pub fn statement(&self, handle: StatementHandle) -> &StatementNode {
        self.nodes.statements.get(handle)
    }

    pub fn statement_mut(&mut self, handle: StatementHandle) -> &mut StatementNode {
        self.nodes.statements.get_mut(handle)
    }

    pub fn statements(&self, span: HandleSpan<StatementNode>) -> &[StatementNode] {
        self.nodes.statements.span_or_empty(span)
    }

    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.paths.expression_handles.span_or_empty(span)
    }

    pub fn reserve_expression_handles(&mut self, count: u32) -> HandleSpan<ExpressionHandle> {
        if count == 0 {
            return HandleSpan::empty();
        }
        self.paths.expression_handles.insert_many(
            std::iter::repeat_with(crate::source_resolved::expression::ExpressionHandle::invalid)
                .take(usize::try_from(count).expect("expression handle span count overflow")),
        )
    }

    pub fn set_expression_handle_at_offset(
        &mut self,
        expressions: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
        offset: u32,
        expression: crate::source_resolved::expression::ExpressionHandle,
    ) {
        *self
            .paths
            .expression_handles
            .get_mut(expressions.handle_at(offset)) = expression;
    }

    pub fn name_path_members(&self, span: HandleSpan<DiagnosticName>) -> &[DiagnosticName] {
        self.paths.name_path_members.span_or_empty(span)
    }

    pub fn transition_target(&self, handle: TransitionTargetHandle) -> &TransitionTargetNode {
        self.nodes.transition_targets.get(handle)
    }

    pub fn insert_transition_target(
        &mut self,
        target: TransitionTargetNode,
    ) -> TransitionTargetHandle {
        self.nodes.transition_targets.insert(target)
    }

    pub fn transition_target_mut(
        &mut self,
        handle: TransitionTargetHandle,
    ) -> &mut TransitionTargetNode {
        self.nodes.transition_targets.get_mut(handle)
    }

    pub fn outcome_proof_selectors(
        &self,
        span: HandleSpan<TableOutcomeProofSelector>,
    ) -> &[TableOutcomeProofSelector] {
        self.nodes.outcome_proof_selectors.span_or_empty(span)
    }

    pub fn statement_count(&self) -> usize {
        self.nodes.statements.len()
    }

    pub fn transition_target_count(&self) -> usize {
        self.nodes.transition_targets.len()
    }

    pub(crate) fn prepare_static_argument_remaps(
        &self,
        expressions: &crate::source_resolved::expression::ExpressionTable,
        frontier: usize,
        rebase: crate::source_selections::AuthoredDeclarationSelectionSuffixRebase,
    ) -> Result<
        Vec<(
            Handle<StatementNode>,
            crate::source_resolved::expression::PreparedStaticArgumentRebase,
        )>,
        (),
    > {
        let mut prepared = Vec::new();
        for (index, (handle, statement)) in self.nodes.statements.iter().enumerate() {
            let StatementNode::Call(call) = statement else {
                continue;
            };
            if call.machine_arguments.is_empty() {
                continue;
            }
            if index < frontier {
                expressions
                    .validate_static_argument_remap(&call.machine_arguments, |occurrence| {
                        rebase.retain_base(occurrence)
                    })?;
            } else if expressions
                .validate_static_argument_remap(&call.machine_arguments, |occurrence| {
                    rebase.rebase_appended(occurrence)
                })?
            {
                let arguments = expressions
                    .prepare_static_argument_remap(&call.machine_arguments, |occurrence| {
                        rebase.rebase_appended(occurrence)
                    })?;
                prepared.push((handle, arguments));
            }
        }
        Ok(prepared)
    }

    pub(crate) fn apply_static_argument_remaps(
        &mut self,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        prepared: Vec<(
            Handle<StatementNode>,
            crate::source_resolved::expression::PreparedStaticArgumentRebase,
        )>,
    ) {
        for (handle, arguments) in prepared {
            let arguments = expressions.apply_static_argument_remap(arguments);
            let StatementNode::Call(call) = self.nodes.statements.get_mut(handle) else {
                unreachable!("prepared folded call remains current")
            };
            call.machine_arguments = arguments;
        }
    }

    pub(crate) fn validate_selection_occurrence_remap(
        &self,
        statement_frontier: usize,
        transition_target_frontier: usize,
        rebase: crate::source_selections::AuthoredDeclarationSelectionSuffixRebase,
    ) -> Result<(), AuthoredSelectionStatementStore> {
        if statement_frontier > self.statement_count() {
            return Err(AuthoredSelectionStatementStore::Statements);
        }
        if transition_target_frontier > self.transition_target_count() {
            return Err(AuthoredSelectionStatementStore::TransitionTargets);
        }

        for (index, (_, statement)) in self.nodes.statements.iter().enumerate() {
            let StatementNode::Call(call) = statement else {
                continue;
            };
            for occurrence in call
                .authored_call_selection
                .into_iter()
                .chain(call.authored_static_argument_selections.iter().copied())
            {
                let valid = if index < statement_frontier {
                    rebase.retain_base(occurrence)
                } else {
                    rebase.rebase_appended(occurrence)
                };
                if valid.is_none() {
                    return Err(AuthoredSelectionStatementStore::Statements);
                }
            }
        }
        for (index, (_, target)) in self.nodes.transition_targets.iter().enumerate() {
            let TransitionTargetNode::Named {
                authored_call_selection: Some(occurrence),
                ..
            } = target
            else {
                continue;
            };
            let valid = if index < transition_target_frontier {
                rebase.retain_base(*occurrence)
            } else {
                rebase.rebase_appended(*occurrence)
            };
            if valid.is_none() {
                return Err(AuthoredSelectionStatementStore::TransitionTargets);
            }
        }

        Ok(())
    }

    pub(crate) fn remap_selection_occurrences(
        &mut self,
        statement_frontier: usize,
        transition_target_frontier: usize,
        rebase: crate::source_selections::AuthoredDeclarationSelectionSuffixRebase,
    ) {
        if rebase.is_identity() {
            return;
        }
        if statement_frontier < self.nodes.statements.len() {
            let statement_handles: Vec<_> = self
                .nodes
                .statements
                .iter_from(statement_frontier)
                .filter_map(|(handle, statement)| {
                    let StatementNode::Call(call) = statement else {
                        return None;
                    };
                    call.authored_call_selection
                        .into_iter()
                        .chain(call.authored_static_argument_selections.iter().copied())
                        .any(|occurrence| rebase.rebase_appended(occurrence) != Some(occurrence))
                        .then_some(handle)
                })
                .collect();
            for handle in statement_handles {
                let StatementNode::Call(call) = self.nodes.statements.get_mut(handle) else {
                    continue;
                };
                call.authored_call_selection = call.authored_call_selection.map(|occurrence| {
                    rebase
                        .rebase_appended(occurrence)
                        .expect("statement occurrence was validated before mutation")
                });
                for occurrence in call.authored_static_argument_selections.iter_mut() {
                    *occurrence = rebase
                        .rebase_appended(*occurrence)
                        .expect("static input occurrence was validated before mutation");
                }
            }
        }
        if transition_target_frontier < self.nodes.transition_targets.len() {
            let target_handles: Vec<_> = self
                .nodes
                .transition_targets
                .iter_from(transition_target_frontier)
                .filter_map(|(handle, target)| {
                    let TransitionTargetNode::Named {
                        authored_call_selection: Some(occurrence),
                        ..
                    } = target
                    else {
                        return None;
                    };
                    (rebase.rebase_appended(*occurrence) != Some(*occurrence)).then_some(handle)
                })
                .collect();
            for handle in target_handles {
                let TransitionTargetNode::Named {
                    authored_call_selection: Some(occurrence),
                    ..
                } = self.nodes.transition_targets.get_mut(handle)
                else {
                    continue;
                };
                *occurrence = rebase
                    .rebase_appended(*occurrence)
                    .expect("extension occurrences were validated before mutation");
            }
        }
    }

    pub fn insert_tree(
        &mut self,
        statement: &Statement,
        source_expressions: &crate::source_resolved::expression::ExpressionTable,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        type_references: &mut crate::source_resolved::types::TypeReferenceTable,
        source_child_type_references: &Arena<crate::source_resolved::types::TypeReference>,
        source_constraints: &Arena<crate::source_resolved::types::DomainConstraint>,
        source_expression_table: &crate::source_resolved::expression::ExpressionTable,
        source_statement_path_members: &Arena<DiagnosticName>,
        copy_expression_handles: bool,
    ) -> StatementHandle {
        self.insert_tree_from_source(
            statement,
            &StatementTransplant {
                source_expressions: crate::source_resolved::expression::ExpressionSource::Table(
                    source_expressions,
                ),
                source_expression_table: ExpressionSource::Table(source_expression_table),
                source_child_type_references,
                source_constraints,
                source_statement_path_members,
                copy_expression_handles,
            },
            expressions,
            type_references,
        )
    }

    pub(crate) fn insert_tree_from_source(
        &mut self,
        statement: &Statement,
        transplant: &StatementTransplant<'_>,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        type_references: &mut crate::source_resolved::types::TypeReferenceTable,
    ) -> StatementHandle {
        match statement {
            Statement::Assembly(handle) => self.insert(StatementNode::Assembly(*handle)),
            Statement::RootBinding(binding) => {
                let receiver = transplant.expression(expressions, binding.receiver);
                let implementation_operand = if binding.implementation_operand.is_valid() {
                    transplant.expression(expressions, binding.implementation_operand)
                } else {
                    crate::source_resolved::expression::ExpressionHandle::invalid()
                };
                self.insert(StatementNode::RootBinding(RootBinding {
                    receiver,
                    implementation_operand,
                    ..binding.clone()
                }))
            }
            Statement::AssemblyFact(fact) => {
                let expression = transplant.expression(expressions, fact.expression);
                self.insert(StatementNode::AssemblyFact(TableAssemblyFact {
                    kind: fact.kind,
                    expression,
                }))
            }
            Statement::Assignment(assignment) => {
                let target = transplant.expression(expressions, assignment.target);
                let value = transplant.expression(expressions, assignment.value);
                self.insert(StatementNode::Assignment(TableAssignment { target, value }))
            }
            Statement::Call(call) => {
                let arguments =
                    self.transplant_expression_span(transplant, call.arguments, expressions);
                let receiver = self.insert_name_path_members(
                    transplant
                        .source_statement_path_members
                        .span_or_empty(call.receiver),
                );
                self.insert(StatementNode::Call(Box::new(TableCall {
                    callee: if call.callee.is_valid() {
                        transplant.expression(expressions, call.callee)
                    } else {
                        crate::source_resolved::expression::ExpressionHandle::invalid()
                    },
                    target_is_static: call.target_is_static,
                    unresolved_name: call.unresolved_name,
                    receiver_root_symbol: call.receiver_root_symbol,
                    receiver_symbol: call.receiver_symbol,
                    target_symbol: call.target_symbol,
                    receiver,
                    target: call.target.clone(),
                    lifetime_arguments: call.lifetime_arguments.clone(),
                    machine_arguments: call.machine_arguments.clone(),
                    arguments,
                    evidence_arguments: call.evidence_arguments.clone(),
                    operational_acknowledgement: call.operational_acknowledgement,
                    discards_result: call.discards_result,
                    authored_call_selection: call.authored_call_selection,
                    authored_static_argument_selections: call
                        .authored_static_argument_selections
                        .clone(),
                })))
            }
            Statement::ProofOutputBindingStatement(package) => {
                let call = transplant.expression(expressions, package.call);
                self.insert(StatementNode::ProofOutputBindingStatement(
                    ProofOutputBindingStatement {
                        machine_symbol: package.machine_symbol,
                        state_symbol: package.state_symbol,
                        statement_index: package.statement_index,
                        bindings: package.bindings.clone(),
                        call,
                    },
                ))
            }
            Statement::Evaluate {
                expression,
                discards_result,
            } => self.insert(StatementNode::Evaluate {
                expression: transplant.expression(expressions, *expression),
                discards_result: *discards_result,
            }),
            Statement::Expression(expression) => {
                let expression = transplant.expression(expressions, *expression);
                self.insert(StatementNode::Expression(expression))
            }
            Statement::LocalData(local_data) => {
                let type_reference = transplant.type_reference(
                    type_references,
                    expressions,
                    &local_data.type_reference,
                );
                let initial_value = if local_data.initial_value.is_valid() {
                    transplant.expression(expressions, local_data.initial_value)
                } else {
                    crate::source_resolved::expression::ExpressionHandle::invalid()
                };
                let pattern_fields = if transplant.copy_expression_handles {
                    expressions.copy_pattern_fields(
                        transplant.source_expressions,
                        local_data.pattern_fields,
                    )
                } else {
                    local_data.pattern_fields
                };
                self.insert(StatementNode::LocalData(TableLocalData {
                    role: local_data.role,
                    symbol: local_data.symbol,
                    name: local_data.name.clone(),
                    type_reference,
                    initial_value,
                    is_mutable: local_data.is_mutable,
                    type_is_inferred: local_data.type_is_inferred,
                    is_operand_capture: local_data.is_operand_capture,
                    relevance: local_data.relevance,
                    pattern_fields,
                }))
            }
            Statement::Transition(transition) => {
                let target =
                    self.insert_transition_target_tree(&transition.target, transplant, expressions);
                let continuation = transition
                    .continuation
                    .as_ref()
                    .map(|target| {
                        self.insert_transition_target_tree(target, transplant, expressions)
                    })
                    .unwrap_or_else(TransitionTargetHandle::invalid);
                let guard = match &transition.guard {
                    TransitionGuard::Always => TransitionGuardNode::Always,
                    TransitionGuard::When(expression) => {
                        TransitionGuardNode::When(transplant.expression(expressions, *expression))
                    }
                };
                let proof_selectors = if transition.proof_selectors.is_empty() {
                    HandleSpan::empty()
                } else {
                    self.nodes.outcome_proof_selectors.insert_many(
                        transition.proof_selectors.iter().map(|selector| {
                            TableOutcomeProofSelector {
                                output_field: selector.output_field.clone(),
                                binding: selector.binding.clone(),
                            }
                        }),
                    )
                };
                let patterns = if transition.patterns.is_empty() {
                    HandleSpan::empty()
                } else if !transplant.copy_expression_handles {
                    self.insert_transition_patterns(transition.patterns.iter().copied())
                } else {
                    let copied = transition
                        .patterns
                        .iter()
                        .map(|pattern| {
                            expressions
                                .copy_transition_pattern(transplant.source_expressions, *pattern)
                        })
                        .collect::<Vec<_>>();
                    self.insert_transition_patterns(copied)
                };
                self.insert(StatementNode::Transition(TableTransition {
                    has_row_guard: matches!(
                        transition.source_guard,
                        Some(TransitionGuard::When(_))
                    ),
                    patterns,
                    target,
                    continuation,
                    guard,
                    proof_selectors,
                    exit: transition.exit,
                    subject_count: transition.subject_count,
                    ends_dispatch: transition.ends_dispatch,
                    source_span: transition.source_span,
                }))
            }
        }
    }

    fn transplant_expression_span(
        &mut self,
        transplant: &StatementTransplant<'_>,
        arguments: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
    ) -> HandleSpan<crate::source_resolved::expression::ExpressionHandle> {
        if arguments.is_empty() {
            return HandleSpan::empty();
        }
        if !transplant.copy_expression_handles {
            let handles = transplant
                .source_expressions
                .table(expressions)
                .expression_handles(arguments);
            if handles.is_empty() {
                return HandleSpan::empty();
            }
            return self
                .paths
                .expression_handles
                .insert_many(handles.iter().copied());
        }
        if let ExpressionSource::Table(source_table) = transplant.source_expressions {
            let source_handles = source_table.expression_handles(arguments);
            if source_handles.is_empty() {
                return HandleSpan::empty();
            }
            let span = self.reserve_expression_handles(
                source_handles
                    .len()
                    .try_into()
                    .expect("expression handle span count overflow"),
            );
            for (offset, &argument) in source_handles.iter().enumerate() {
                let argument = transplant.expression(expressions, argument);
                self.set_expression_handle_at_offset(
                    span,
                    offset
                        .try_into()
                        .expect("expression handle span count overflow"),
                    argument,
                );
            }
            return span;
        }
        let count = transplant
            .source_expressions
            .table(expressions)
            .expression_handles(arguments)
            .len();
        if count == 0 {
            return HandleSpan::empty();
        }
        let span = self.reserve_expression_handles(
            count
                .try_into()
                .expect("expression handle span count overflow"),
        );

        for offset in 0..count {
            let argument = transplant
                .source_expressions
                .table(expressions)
                .expression_handles(arguments)[offset];
            let argument = transplant.expression(expressions, argument);
            self.set_expression_handle_at_offset(
                span,
                offset
                    .try_into()
                    .expect("expression handle span count overflow"),
                argument,
            );
        }

        span
    }

    pub fn insert_name_path_members(
        &mut self,
        path: &[DiagnosticName],
    ) -> HandleSpan<DiagnosticName> {
        if path.is_empty() {
            return HandleSpan::empty();
        }
        self.paths
            .name_path_members
            .insert_many(path.iter().cloned())
    }

    fn insert_transition_target_tree(
        &mut self,
        target: &TransitionTarget,
        transplant: &StatementTransplant<'_>,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
    ) -> TransitionTargetHandle {
        let target = match target {
            TransitionTarget::Named(named) => TransitionTargetNode::Named {
                operational_acknowledgement: named.operational_acknowledgement,
                path: TableNamePath {
                    unresolved_name: named.unresolved_name,
                    members: self.insert_name_path_members(
                        transplant
                            .source_statement_path_members
                            .span_or_empty(named.path),
                    ),
                    receiver_symbol: named.receiver_symbol,
                    head_symbol: named.head_symbol,
                    symbol: named.symbol,
                },
                arguments: self.transplant_expression_span(
                    transplant,
                    named.arguments,
                    expressions,
                ),
                evidence_arguments: named.evidence_arguments.clone(),
                source_span: named.source_span,
                authored_call_selection: named.authored_call_selection,
            },
            TransitionTarget::Value(expression) => {
                TransitionTargetNode::Value(transplant.expression(expressions, *expression))
            }
            TransitionTarget::Terminal => TransitionTargetNode::Terminal,
        };

        self.insert_transition_target(target)
    }
}

pub(crate) struct StatementTransplant<'tree> {
    pub(crate) source_expressions: crate::source_resolved::expression::ExpressionSource<'tree>,
    pub(crate) source_expression_table: crate::source_resolved::expression::ExpressionSource<'tree>,
    pub(crate) source_child_type_references:
        &'tree Arena<crate::source_resolved::types::TypeReference>,
    pub(crate) source_constraints: &'tree Arena<crate::source_resolved::types::DomainConstraint>,
    pub(crate) source_statement_path_members: &'tree Arena<DiagnosticName>,
    pub(crate) copy_expression_handles: bool,
}

impl StatementTransplant<'_> {
    fn expression(
        &self,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        expression: crate::source_resolved::expression::ExpressionHandle,
    ) -> crate::source_resolved::expression::ExpressionHandle {
        if self.copy_expression_handles {
            self.source_expressions.copy_into(expressions, expression)
        } else {
            expression
        }
    }

    fn type_reference(
        &self,
        type_references: &mut crate::source_resolved::types::TypeReferenceTable,
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        type_reference: &crate::source_resolved::types::TypeReference,
    ) -> crate::source_resolved::types::TypeReferenceHandle {
        type_references.insert_tree_from_source(
            type_reference,
            expressions,
            self.source_child_type_references,
            self.source_constraints,
            self.source_expression_table,
        )
    }
}

impl Default for StatementTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum StatementNode {
    Assembly(Handle<AssemblyControlFlow>),
    RootBinding(RootBinding),
    AssemblyFact(TableAssemblyFact),
    Assignment(TableAssignment),
    Call(Box<TableCall>),
    ProofOutputBindingStatement(ProofOutputBindingStatement),
    Expression(crate::source_resolved::expression::ExpressionHandle),
    Evaluate {
        expression: crate::source_resolved::expression::ExpressionHandle,
        discards_result: bool,
    },
    LocalData(TableLocalData),
    Transition(TableTransition),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableAssemblyFact {
    pub kind: AssemblyFactKind,
    pub expression: crate::source_resolved::expression::ExpressionHandle,
}

impl Default for StatementNode {
    fn default() -> Self {
        Self::Expression(crate::source_resolved::expression::ExpressionHandle::invalid())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableAssignment {
    pub target: crate::source_resolved::expression::ExpressionHandle,
    pub value: crate::source_resolved::expression::ExpressionHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TableCall {
    pub callee: crate::source_resolved::expression::ExpressionHandle,
    pub target_is_static: bool,
    pub unresolved_name: crate::source_symbols::UnresolvedName,
    pub receiver_root_symbol: SymbolHandle,
    pub receiver_symbol: SymbolHandle,
    pub target_symbol: SymbolHandle,
    pub receiver: HandleSpan<DiagnosticName>,
    pub target: DiagnosticName,
    pub lifetime_arguments: Box<[DiagnosticName]>,
    pub machine_arguments: Box<[crate::source_resolved::expression::StaticMachineArgument]>,
    pub arguments: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
    pub evidence_arguments: Box<[DiagnosticName]>,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
    pub discards_result: bool,
    pub authored_call_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub authored_static_argument_selections:
        Box<[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TableLocalData {
    pub role: language_core::LocalBindingRole,
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub type_reference: crate::source_resolved::types::TypeReferenceHandle,
    pub initial_value: crate::source_resolved::expression::ExpressionHandle,
    pub is_mutable: bool,
    pub type_is_inferred: bool,
    pub is_operand_capture: bool,
    pub relevance: language_core::BindingRelevance,
    /// The fields a record pattern names, each bound or waived;
    /// empty unless `role` is `RecordPattern`.
    pub pattern_fields: HandleSpan<crate::source_resolved::expression::TableMatchField>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TransitionPattern {
    pub is_structural: bool,
    pub subject: ExpressionHandle,
    pub capture: Handle<crate::source_resolved::expression::MatchSubjectCapture>,
    pub pattern: crate::source_resolved::expression::TableDestructurePattern,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableTransition {
    /// The combined guard tests the matched components before an authored row guard.
    pub has_row_guard: bool,
    pub patterns: HandleSpan<TransitionPattern>,
    pub target: TransitionTargetHandle,
    pub continuation: TransitionTargetHandle,
    pub guard: TransitionGuardNode,
    pub proof_selectors: HandleSpan<TableOutcomeProofSelector>,
    pub exit: TransitionExit,
    /// Number of subjects in the authored dispatch, including wildcard components.
    pub subject_count: u32,
    /// The last arm owes coverage on every remaining arrival.
    pub ends_dispatch: bool,
    pub source_span: SourceSpan,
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
            exit: Default::default(),
            subject_count: 0,
            ends_dispatch: true,
            source_span: SourceSpan::default(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableOutcomeProofSelector {
    pub output_field: DiagnosticName,
    pub binding: DiagnosticName,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TransitionGuardNode {
    Always,
    When(crate::source_resolved::expression::ExpressionHandle),
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum TransitionTargetNode {
    Named {
        operational_acknowledgement: language_core::CallOperationalAcknowledgement,
        path: TableNamePath,
        arguments: HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
        evidence_arguments: Box<[DiagnosticName]>,
        source_span: SourceSpan,
        authored_call_selection:
            Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    },
    Value(crate::source_resolved::expression::ExpressionHandle),
    #[default]
    Terminal,
}

pub type TableNamePath = crate::source_symbols::StatementNameResolution<DiagnosticName>;

#[cfg(test)]
mod tests {
    use super::{
        NamedTransitionTarget, NamedTransitionTargetStorage, Statement, StatementNode,
        StatementTable, TableCall, Transition, TransitionGuard, TransitionTarget,
        TransitionTargetNode,
    };
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind;
    use crate::source_resolved::expression::{ExpressionNode, ExpressionTable};
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::types::TypeReferenceTable;
    use crate::source_selections::AuthoredDeclarationSelections;
    use arena::{Handle, RetainedArena as Arena};
    use source_text::{SourceId, SourceSpan, Span};
    use symbols::SymbolHandle;

    fn selection_ledger(start: usize, symbol: u32) -> AuthoredDeclarationSelections {
        let mut ledger = AuthoredDeclarationSelections::default();
        ledger
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(start, start + 1)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                SymbolHandle::from_arena_index(symbol),
            )
            .expect("selection row");
        ledger
    }

    #[test]
    fn authored_selection_rebase_covers_folded_calls_and_named_transition_targets() {
        let mut combined = selection_ledger(1, 2);
        let extension = combined
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(3, 4)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                SymbolHandle::from_arena_index(3),
            )
            .expect("extension selection");
        let mut destination = selection_ledger(1, 2);
        destination
            .record_resolved(
                SourceSpan::new(SourceId(1), Span::new(2, 3)),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::MemberAccess,
                SymbolHandle::from_arena_index(4),
            )
            .expect("later-phase row");
        let (_, rebase) = combined
            .replace_prefix_and_rebase_suffix(1, &destination)
            .expect("compatible prefix");
        let shifted = rebase
            .rebase_extension(extension)
            .expect("extension mapping");

        let mut table = StatementTable::new();
        table
            .nodes
            .statements
            .insert(StatementNode::Call(Box::new(TableCall {
                authored_call_selection: Some(extension),
                ..Default::default()
            })));
        let target = table
            .nodes
            .transition_targets
            .insert(TransitionTargetNode::Named {
                operational_acknowledgement: Default::default(),
                path: Default::default(),
                arguments: Default::default(),
                evidence_arguments: Default::default(),
                source_span: Default::default(),
                authored_call_selection: Some(extension),
            });

        table
            .validate_selection_occurrence_remap(0, 0, rebase)
            .expect("extension-owned folded stores");
        table.remap_selection_occurrences(0, 0, rebase);

        let StatementNode::Call(call) = table.statement(Handle::from_arena_index(1)) else {
            panic!("folded call")
        };
        assert_eq!(call.authored_call_selection, Some(shifted));
        let TransitionTargetNode::Named {
            authored_call_selection,
            ..
        } = table.transition_target(target)
        else {
            panic!("folded named transition target")
        };
        assert_eq!(*authored_call_selection, Some(shifted));
    }

    #[test]
    fn statement_table_stores_transition_payloads_as_handles() {
        let target_symbol = SymbolHandle::from_arena_index(7);
        let mut source_expressions = ExpressionTable::new();
        let mut arguments = arena::HandleSpan::empty();
        let first_argument = source_expressions.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(1),
        ));
        source_expressions.push_expression_handle(&mut arguments, first_argument);
        let second_argument = source_expressions.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(2),
        ));
        source_expressions.push_expression_handle(&mut arguments, second_argument);
        let guard = source_expressions.insert(ExpressionNode::Boolean(true));
        let mut source_statement_path_members = Arena::new();
        let path = source_statement_path_members.insert_many([DiagnosticName::generated("next")]);
        let statement = Statement::Transition(Transition {
            source_guard: None,
            patterns: Default::default(),
            target: TransitionTarget::Named(NamedTransitionTarget {
                receiver_symbol: Default::default(),
                head_symbol: target_symbol,
                symbol: target_symbol,
                storage: NamedTransitionTargetStorage {
                    callee: Default::default(),
                    operational_acknowledgement: Default::default(),
                    path,
                    arguments,
                    evidence_arguments: Box::default(),
                    source_span: Default::default(),
                    authored_call_selection: None,
                    unresolved_name: Default::default(),
                },
            }),
            continuation: None,
            guard: TransitionGuard::When(guard),
            proof_selectors: Box::default(),
            exit: Default::default(),
            subject_count: 0,
            ends_dispatch: true,
            source_span: Default::default(),
        });

        let mut statements = StatementTable::new();
        let mut expressions = ExpressionTable::new();
        let mut type_references = TypeReferenceTable::new();
        let child_type_references = Arena::new();
        let type_constraints = Arena::new();
        let statement = statements.insert_tree(
            &statement,
            &source_expressions,
            &mut expressions,
            &mut type_references,
            &child_type_references,
            &type_constraints,
            &source_expressions,
            &source_statement_path_members,
            true,
        );

        let StatementNode::Transition(transition) = statements.statement(statement) else {
            panic!("statement should lower to a table transition");
        };
        let TransitionTargetNode::Named {
            path, arguments, ..
        } = statements.transition_target(transition.target)
        else {
            panic!("transition target should be named");
        };

        assert_eq!(path.members.count(), 1);
        assert_eq!(path.symbol, target_symbol);
        assert_eq!(arguments.count(), 2);
        assert_eq!(expressions.expression_count(), 3);
    }
}
