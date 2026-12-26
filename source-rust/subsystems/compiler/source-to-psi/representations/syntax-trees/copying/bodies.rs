// Recursive copying of states, signatures, statements, expressions, patterns,
// and type references for `SyntaxCopy`.

use crate::SyntaxTrees;
use crate::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MatchSubjectCapture,
    StaticMachineArgument, TableAtomicExpression, TableBinaryExpression, TableBlockExpression,
    TableBorrowExpression, TableCallExpression, TableCastExpression, TableDestructurePattern,
    TableIndexedExpression, TableMatchArm, TableMatchExpression, TableMatchField,
    TableMemberExpression, TableMembershipExpression, TableRangeExpression, TableSavedSubject,
    TableStructLiteral, TableStructLiteralField, TableUnaryExpression,
};
use crate::identifier::Identifier;
use crate::item::{
    State, StateHandle, StateParameterHandle, StateParameterNode, StateSignature,
    StateSignatureHandle,
};
use crate::item_copies::{SyntaxCopy, exact_substitution};
use crate::statement::{
    AssemblyBlock, AssemblyControlFlow, RootBinding, StatementHandle, StatementNode,
    TableAssemblyFact, TableAssignment, TableCall, TableLocalData,
    TableProofOutputBindingStatement, TableTransition, TransitionGuardNode, TransitionTargetHandle,
    TransitionTargetNode,
};
use crate::types::{DomainConstraint, TypeReferenceHandle, TypeReferenceNode};
use arena::{Handle, HandleSpan};

macro_rules! copied_state_signature {
    ($self:ident, $other:ident, $signature:ident) => {{
        StateSignature {
            name: $signature.name.clone(),
            spelling: $signature.spelling,
            lifetime_parameters: $signature.lifetime_parameters.clone(),
            type_parameters: $self.copy_type_parameter_span($other, $signature.type_parameters),
            conformance_bounds: $signature
                .conformance_bounds
                .iter()
                .map(|bound| crate::item::GenericConformanceBound {
                    binder: bound.binder.clone(),
                    trait_name: bound.trait_name.clone(),
                    lifetime_arguments: bound
                        .lifetime_arguments
                        .iter()
                        .map(|name| $self.copied_lifetime($other, name))
                        .collect(),
                    arguments: $self.copy_type_reference_handle_span($other, bound.arguments),
                })
                .collect(),
            parameters: $self.copy_state_parameter_handle_span($other, $signature.parameters),
            native_callback_parameters: $signature.native_callback_parameters.clone(),
            return_type: $self.copy_type_reference_handle($other, $signature.return_type),
            service_reach_is_installation_bound: $signature.service_reach_is_installation_bound,
            service_reach_keyword_source_spans: $signature
                .service_reach_keyword_source_spans
                .clone(),
            service_reaches: $self
                .copy_type_reference_handle_span($other, $signature.service_reaches),
            invokes: $self.copy_type_reference_handle_span($other, $signature.invokes),
            suspends_keyword_source_spans: $signature.suspends_keyword_source_spans.clone(),
            blocks_keyword_source_spans: $signature.blocks_keyword_source_spans.clone(),
            suspends: $signature.suspends,
            blocks: $signature.blocks,
            suspend_modality: $signature.suspend_modality,
            block_modality: $signature.block_modality,
            admitted_same_stack_bytes: $signature.admitted_same_stack_bytes,
            contracts: $self.copy_capability_contract_span($other, $signature.contracts),
            default_body: $signature
                .default_body
                .map(|body| crate::item::MachineBody {
                    assembly_target_requirement: body.assembly_target_requirement,
                    statements: $self.copy_statement_handle_span($other, body.statements),
                    nested_machines: $self.copy_nested_machines($other, body.nested_machines),
                }),
            terminates_guarantee: $signature.terminates_guarantee,
            contract_axes: $signature.contract_axes,
        }
    }};
}

// :ReserveRowBeforeRecurse
// Arena `HandleSpan`s must be contiguous, but copying nested expressions or
// statements can append inner rows to the exact same arena page. We copy the
// first element, reserve the remaining slots in one contiguous allocation, and
// fill them in place after each recursive call returns.
fn row_slots<T: Copy + Default>(first: T, remaining: usize) -> impl Iterator<Item = T> {
    std::iter::once(first).chain(std::iter::repeat_n(T::default(), remaining))
}

impl SyntaxCopy<'_> {
    /// A declaration operand keeps its name and telescope. A structural type or
    /// computed constant keeps its type-reference node, as it does at a written call.
    fn static_argument_for_actual(&self, actual: TypeReferenceHandle) -> StaticMachineArgument {
        let reference = || StaticMachineArgument {
            type_reference: actual,
            ..Default::default()
        };
        match self.type_references.type_reference(actual) {
            TypeReferenceNode::Named(name) => StaticMachineArgument {
                path: std::sync::Arc::from([name.clone()]),
                ..Default::default()
            },
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => StaticMachineArgument {
                path: std::sync::Arc::from([base_name.clone()]),
                application: Some(std::sync::Arc::new(
                    crate::expression::StaticSymbolApplication {
                        member: arena::Handle::invalid(),
                        lifetime_arguments: lifetime_arguments.clone().into(),
                        arguments: self
                            .type_references
                            .type_reference_handles(*arguments)
                            .iter()
                            .map(|argument| self.static_argument_for_actual(*argument))
                            .collect(),
                    },
                )),
                ..Default::default()
            },
            TypeReferenceNode::StaticSelection(argument) => (**argument).clone(),
            TypeReferenceNode::ConstExpression(expression) => {
                match self.expressions.expression(*expression) {
                    ExpressionNode::Integer(literal) => StaticMachineArgument {
                        const_literal: Some(literal.clone()),
                        ..Default::default()
                    },
                    ExpressionNode::Name {
                        members,
                        application,
                    } => StaticMachineArgument {
                        path: self.expressions.identifier_path_members(*members).into(),
                        application: application.clone(),
                        ..Default::default()
                    },
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => reference(),
                }
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => reference(),
        }
    }

    pub fn copy_static_machine_argument(
        &mut self,
        other: &SyntaxTrees,
        argument: &StaticMachineArgument,
    ) -> StaticMachineArgument {
        let mut copied = argument.clone();
        self.remap_static_machine_argument(other, &mut copied);
        copied
    }

    pub(crate) fn remap_static_machine_argument(
        &mut self,
        other: &SyntaxTrees,
        argument: &mut StaticMachineArgument,
    ) {
        if (!self.static_name_substitutions.is_empty() || !self.scoped_arguments.is_empty())
            && !argument.type_reference.is_valid()
            && argument.application.is_none()
            && argument.const_literal.is_none()
            && argument.evidence_projection.is_none()
            && let [name] = argument.path.as_ref()
        {
            // An alias formal is selected at this authored operand. A copied
            // header may also supply a lexical argument by its original name.
            let name_str = name.as_str(other);
            if let Some(&actual) =
                exact_substitution(self.static_name_substitutions, name.source_span(), name_str)
            {
                *argument = StaticMachineArgument {
                    type_reference: actual,
                    ..Default::default()
                };
                return;
            }
            if !self.scoped_arguments.is_empty()
                && let Some(actual) = self
                    .scoped_arguments
                    .iter()
                    .find(|arg| arg.binder.as_ref() == name_str)
            {
                *argument = self.static_argument_for_actual(actual.ty);
                return;
            }
        }
        argument.type_reference = self.copy_type_reference_handle(other, argument.type_reference);
        if let Some(application) = &mut argument.application {
            let lifetime_arguments = application
                .lifetime_arguments
                .iter()
                .map(|name| self.copied_lifetime(other, name))
                .collect();
            let arguments = application
                .arguments
                .iter()
                .map(|nested| self.copy_static_machine_argument(other, nested))
                .collect();
            let member = if application.member.is_valid() {
                let member = other
                    .expressions
                    .static_member(application.member)
                    .expect("qualified static member belongs to the copied syntax table");
                let copied = self.copy_static_machine_argument(other, member);
                self.expressions.insert_static_member(copied)
            } else {
                application.member
            };
            *application = std::sync::Arc::new(crate::expression::StaticSymbolApplication {
                member,
                lifetime_arguments,
                arguments,
            });
        }
    }

    pub(crate) fn copy_state_handle_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<StateHandle>,
    ) -> HandleSpan<StateHandle> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_mapped_span(
            other.items.state_handles(span).iter().copied(),
            |this, handle| {
                let state = other.items.state(handle);
                let parameters = this.copy_state_parameter_handle_span(other, state.parameters);
                let return_type = this.copy_type_reference_handle(other, state.return_type);
                let contracts = this.copy_capability_contract_span(other, state.contracts);
                let statements = this.copy_statement_handle_span(other, state.statements);
                this.items.insert_state(&State {
                    assembly_target_requirement: state.assembly_target_requirement,
                    name: state.name.clone(),
                    parameters,
                    return_type,
                    contracts,
                    statements,
                })
            },
            |this, handle| this.items.append_state_handle(handle),
        )
    }

    pub(crate) fn copy_state_signature_handle_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<StateSignatureHandle>,
    ) -> HandleSpan<StateSignatureHandle> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_mapped_span(
            other.items.state_signatures(span).iter().copied(),
            |this, handle| {
                let signature = other.items.state_signature(handle);
                let copied_signature = this.copy_state_signature(other, signature);
                this.items.insert_state_signature(&copied_signature)
            },
            |this, handle| this.items.append_state_signature_handle(handle),
        )
    }

    pub(crate) fn copy_state_signature(
        &mut self,
        other: &SyntaxTrees,
        signature: &StateSignature,
    ) -> StateSignature {
        self.with_binders(
            other,
            signature.type_parameters,
            &signature.lifetime_parameters,
            |scope| copied_state_signature!(scope, other, signature),
        )
    }

    pub(crate) fn copy_state_parameter_handle_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<StateParameterHandle>,
    ) -> HandleSpan<StateParameterHandle> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_mapped_span(
            other.items.state_parameters(span).iter().copied(),
            |this, handle| {
                let parameter = other.items.state_parameter(handle);
                let type_reference =
                    this.copy_type_reference_handle(other, parameter.type_reference);
                this.items.insert_state_parameter_node(StateParameterNode {
                    name: parameter.name.clone(),
                    type_reference,
                    is_const: parameter.is_const,
                    is_mutable: parameter.is_mutable,
                    relevance: parameter.relevance,
                })
            },
            |this, handle| this.items.append_state_parameter_handle(handle),
        )
    }

    fn copy_statement_handle(
        &mut self,
        other: &SyntaxTrees,
        handle: StatementHandle,
    ) -> StatementHandle {
        let statement = self.copy_statement_node(other, other.statements.statement(handle));
        self.statements.insert(statement)
    }

    fn copy_statement_handle_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<StatementHandle>,
    ) -> HandleSpan<StatementHandle> {
        self.copy_handle_row(
            other,
            other.items.statements(span),
            Self::copy_statement_handle,
            |this, first, remaining| {
                this.items
                    .insert_statement_handles(row_slots(first, remaining))
            },
            |this, slot, statement| this.items.set_statement_handle(slot, statement),
        )
    }

    fn copy_block_expression(
        &mut self,
        other: &SyntaxTrees,
        block: TableBlockExpression,
    ) -> TableBlockExpression {
        let statements = self.copy_handle_row(
            other,
            other.statements.block_statements(block.statements),
            Self::copy_statement_handle,
            |this, first, remaining| {
                this.statements
                    .insert_block_statements(row_slots(first, remaining))
            },
            |this, slot, statement| this.statements.set_block_statement(slot, statement),
        );
        TableBlockExpression {
            statements,
            tail: self.copy_expression_handle(other, block.tail),
        }
    }

    pub(crate) fn copy_authored_assembly(
        &mut self,
        other: &SyntaxTrees,
        assembly: &crate::statement::AuthoredAssembly,
    ) -> crate::statement::AuthoredAssembly {
        let requires = assembly
            .requires
            .iter()
            .map(|&expr| self.copy_expression_handle(other, expr))
            .collect();
        let ensures = assembly
            .ensures
            .iter()
            .map(|&expr| self.copy_expression_handle(other, expr))
            .collect();
        let registers = assembly
            .registers
            .iter()
            .map(|(name, value)| (name.clone(), self.copy_expression_handle(other, *value)))
            .collect();
        let blocks = assembly
            .blocks
            .iter()
            .map(|block| crate::statement::AuthoredAssemblyBlock {
                parent: block.parent,
                adjacent: block.adjacent.clone(),
                label: block.label.clone(),
                requires: block
                    .requires
                    .iter()
                    .map(|&expr| self.copy_expression_handle(other, expr))
                    .collect(),
                ensures: block
                    .ensures
                    .iter()
                    .map(|&expr| self.copy_expression_handle(other, expr))
                    .collect(),
                ranking: block
                    .ranking
                    .map(|expr| self.copy_expression_handle(other, expr)),
                instructions: block
                    .instructions
                    .iter()
                    .map(|instruction| crate::statement::AssemblyInstruction {
                        mnemonic: instruction.mnemonic.clone(),
                        operands: self.copy_assembly_operands(other, &instruction.operands),
                        source_span: instruction.source_span,
                    })
                    .collect(),
            })
            .collect();
        crate::statement::AuthoredAssembly {
            source_span: assembly.source_span,
            requires,
            ensures,
            registers,
            blocks,
        }
    }

    pub(crate) fn copy_assembly_operands(
        &mut self,
        other: &SyntaxTrees,
        operands: &crate::statement::AssemblyOperands,
    ) -> crate::statement::AssemblyOperands {
        match operands {
            crate::statement::AssemblyOperands::Expressions(values) => {
                crate::statement::AssemblyOperands::Expressions(
                    values
                        .iter()
                        .map(|&value| self.copy_expression_handle(other, value))
                        .collect(),
                )
            }
            crate::statement::AssemblyOperands::Transition(target) => {
                crate::statement::AssemblyOperands::Transition(
                    self.copy_transition_target(other, *target),
                )
            }
        }
    }

    pub(crate) fn copy_statement_node(
        &mut self,
        other: &SyntaxTrees,
        statement: &StatementNode,
    ) -> StatementNode {
        match statement {
            StatementNode::AuthoredAssembly(handle) => {
                let assembly =
                    self.copy_authored_assembly(other, other.statements.authored_assembly(*handle));
                StatementNode::AuthoredAssembly(self.statements.insert_authored_assembly(assembly))
            }
            StatementNode::Assembly(handle) => {
                let graph = other.statements.assembly(*handle);
                let blocks: Vec<_> = other
                    .statements
                    .assembly_blocks(graph.blocks)
                    .iter()
                    .map(|block| {
                        let requires: Vec<_> = other
                            .statements
                            .assembly_expressions(block.requires)
                            .iter()
                            .map(|expression| self.copy_expression_handle(other, *expression))
                            .collect();
                        let ensures: Vec<_> = other
                            .statements
                            .assembly_expressions(block.ensures)
                            .iter()
                            .map(|expression| self.copy_expression_handle(other, *expression))
                            .collect();
                        let instructions: Vec<_> = other
                            .statements
                            .assembly_instructions(block.instructions)
                            .iter()
                            .map(|&handle| self.copy_statement_handle(other, handle))
                            .collect();
                        let ranking: Vec<_> = other
                            .statements
                            .assembly_expressions(block.ranking)
                            .iter()
                            .map(|expression| self.copy_expression_handle(other, *expression))
                            .collect();
                        AssemblyBlock {
                            label: block.label.clone(),
                            requires: self.statements.insert_assembly_expressions(requires),
                            ensures: self.statements.insert_assembly_expressions(ensures),
                            ranking: self.statements.insert_assembly_expressions(ranking),
                            instructions: self
                                .statements
                                .insert_assembly_instructions(instructions),
                            exit: block.exit.clone(),
                        }
                    })
                    .collect();
                let primitives: Vec<_> = other
                    .statements
                    .assembly_expressions(graph.primitives)
                    .iter()
                    .map(|expression| self.copy_expression_handle(other, *expression))
                    .collect();
                let primitives = self.statements.insert_assembly_expressions(primitives);
                let mut scratch = graph.scratch;
                for expression in &mut scratch {
                    if expression.is_valid() {
                        *expression = self.copy_expression_handle(other, *expression);
                    }
                }
                let blocks = self.statements.insert_assembly_blocks(blocks);
                StatementNode::Assembly(self.statements.insert_assembly(AssemblyControlFlow {
                    realized_clobbers: graph.realized_clobbers.clone(),
                    target_requirement: graph.target_requirement,
                    blocks,
                    scratch,
                    primitives,
                }))
            }
            StatementNode::RootBinding(binding_handle) => {
                let binding = other.statements.root_binding(*binding_handle);
                let copied = RootBinding {
                    receiver: self.copy_expression_handle(other, binding.receiver),
                    implementation_operand: self
                        .copy_expression_handle(other, binding.implementation_operand),
                    ..binding.clone()
                };
                StatementNode::RootBinding(self.statements.insert_root_binding(copied))
            }
            StatementNode::AssemblyFact(fact) => StatementNode::AssemblyFact(TableAssemblyFact {
                kind: fact.kind,
                expression: self.copy_expression_handle(other, fact.expression),
            }),
            StatementNode::Assignment(assignment) => StatementNode::Assignment(TableAssignment {
                target: self.copy_expression_handle(other, assignment.target),
                value: self.copy_expression_handle(other, assignment.value),
            }),
            StatementNode::Call(call) => StatementNode::Call(TableCall {
                expression: self.copy_expression_handle(other, call.expression),
                discards_result: call.discards_result,
            }),
            StatementNode::ProofOutputBindingStatement(binding) => {
                StatementNode::ProofOutputBindingStatement(TableProofOutputBindingStatement {
                    bindings: self.statements.insert_proof_output_selectors(
                        other
                            .statements
                            .proof_output_selectors(binding.bindings)
                            .iter()
                            .cloned(),
                    ),
                    call: self.copy_expression_handle(other, binding.call),
                })
            }
            StatementNode::Expression(value) => {
                StatementNode::Expression(self.copy_expression_handle(other, *value))
            }
            StatementNode::LocalData(local_handle) => {
                let local_data = other.statements.local_data(*local_handle);
                let copied = TableLocalData {
                    role: local_data.role,
                    name: local_data.name.clone(),
                    type_reference: self
                        .copy_type_reference_handle(other, local_data.type_reference),
                    initial_value: self.copy_expression_handle(other, local_data.initial_value),
                    is_mutable: local_data.is_mutable,
                    relevance: local_data.relevance,
                    pattern_fields: self.copy_match_fields(other, local_data.pattern_fields),
                };
                StatementNode::LocalData(self.statements.insert_local_data(copied))
            }
            StatementNode::Dispatch(handle) => {
                let dispatch = other.statements.dispatch(*handle);
                let subjects = self.copy_dispatch_subjects(other, dispatch.subjects);
                let arms = dispatch
                    .arms
                    .iter()
                    .map(|arm| {
                        let patterns = arm
                            .patterns
                            .iter()
                            .zip(subjects.handles())
                            .map(|(pattern, slot)| {
                                let capture = self.copy_capture(other, pattern.capture, slot);
                                let pattern = self.copy_match_pattern(other, pattern.pattern);
                                crate::statement::DispatchPattern { capture, pattern }
                            })
                            .collect();
                        crate::statement::DispatchArm {
                            patterns,
                            guard: match arm.guard {
                                TransitionGuardNode::Always => TransitionGuardNode::Always,
                                TransitionGuardNode::When(value) => TransitionGuardNode::When(
                                    self.copy_expression_handle(other, value),
                                ),
                            },
                            target: self.copy_transition_target(other, arm.target),
                            source_span: arm.source_span,
                        }
                    })
                    .collect();
                StatementNode::Dispatch(self.statements.insert_dispatch(
                    crate::statement::TableDispatch {
                        subjects,
                        arms,
                        subjects_span: dispatch.subjects_span,
                        source_span: dispatch.source_span,
                    },
                ))
            }
            StatementNode::Transition(transition_handle) => {
                let transition = other.statements.transition(*transition_handle);
                let patterns = if transition.patterns.is_empty() {
                    HandleSpan::empty()
                } else {
                    let patterns = other
                        .statements
                        .transition_patterns(transition.patterns)
                        .iter()
                        .map(|source| crate::statement::TransitionPattern {
                            is_structural: source.is_structural,
                            subject: self.copy_expression_handle(other, source.subject),
                            capture: self.copy_match_subject(other, source.capture),
                            pattern: self.copy_destructure_pattern(other, source.pattern),
                        })
                        .collect::<Vec<_>>();
                    self.statements.insert_transition_patterns(patterns)
                };
                let proof_selectors = if transition.proof_selectors.is_empty() {
                    HandleSpan::empty()
                } else {
                    self.statements.insert_outcome_proof_selectors(
                        other
                            .statements
                            .outcome_proof_selectors(transition.proof_selectors)
                            .iter()
                            .cloned(),
                    )
                };
                let copied = TableTransition {
                    patterns,
                    target: self.copy_transition_target(other, transition.target),
                    continuation: self.copy_transition_target(other, transition.continuation),
                    guard: match transition.guard {
                        TransitionGuardNode::Always => TransitionGuardNode::Always,
                        TransitionGuardNode::When(expression) => TransitionGuardNode::When(
                            self.copy_expression_handle(other, expression),
                        ),
                    },
                    proof_selectors,
                    exit: transition.exit,
                    subject_count: transition.subject_count,
                    ends_dispatch: transition.ends_dispatch,
                    source_span: transition.source_span,
                };
                StatementNode::Transition(self.statements.insert_transition(copied))
            }
        }
    }

    fn copy_transition_target(
        &mut self,
        other: &SyntaxTrees,
        handle: TransitionTargetHandle,
    ) -> TransitionTargetHandle {
        if !handle.is_valid() {
            return TransitionTargetHandle::invalid();
        }

        let target = match other.statements.transition_target(handle) {
            TransitionTargetNode::Named(call) => {
                TransitionTargetNode::Named(self.copy_expression_handle(other, *call))
            }
            TransitionTargetNode::Value(value) => {
                TransitionTargetNode::Value(self.copy_expression_handle(other, *value))
            }
            TransitionTargetNode::Terminal => TransitionTargetNode::Terminal,
        };

        self.statements.insert_transition_target(target)
    }

    pub(crate) fn copy_type_reference_handle(
        &mut self,
        other: &SyntaxTrees,
        handle: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        if !handle.is_valid() {
            return TypeReferenceHandle::invalid();
        }

        let supplied = if self.type_substitutions.is_empty() {
            None
        } else {
            self.type_substitutions
                .iter()
                .find_map(|(source, actual)| (*source == handle).then_some(*actual))
        };
        let lexical = if !self.scoped_arguments.is_empty()
            && let TypeReferenceNode::Named(name) = other.type_references.type_reference(handle)
        {
            let name_str = name.as_str(other);
            self.scoped_arguments
                .iter()
                .find(|arg| arg.binder.as_ref() == name_str)
                .map(|arg| arg.ty)
        } else {
            None
        };
        if let Some(actual) = supplied.or(lexical) {
            let mut origins = other
                .type_references
                .type_alias_applications(handle)
                .peekable();
            if origins.peek().is_none() && lexical.is_none() {
                self.supplied_type_copies.push(actual);
                return actual;
            }
            let copied = self.type_references.fresh_type_occurrence(actual);
            for origin in origins {
                let application = self.copy_type_reference_handle(other, origin.application);
                self.type_references.retain_type_alias_application(
                    crate::types::TypeAliasApplicationOrigin {
                        instance: copied,
                        application,
                        declaration: origin.declaration,
                        definition_references: origin.definition_references.clone(),
                    },
                );
            }
            self.supplied_type_copies.push(copied);
            return copied;
        }

        let copied = match other.type_references.type_reference(handle) {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let referee = self.copy_type_reference_handle(other, *referee);
                let lifetime = lifetime
                    .as_ref()
                    .map(|name| self.copied_lifetime(other, name));
                self.type_references
                    .insert_reference_with_lifetime(referee, *access, lifetime)
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_type = self.copy_type_reference_handle(other, *base_type);
                let constraints = self.copy_constraint_span(other, *constraints);
                self.type_references
                    .insert_constrained(base_type, constraints)
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let element_type = self.copy_type_reference_handle(other, *element_type);
                let length = match length {
                    crate::types::FixedArrayLength::Expression(use_type) => {
                        crate::types::FixedArrayLength::Expression(
                            self.copy_type_reference_handle(other, *use_type),
                        )
                    }
                    crate::types::FixedArrayLength::ConstParameter(name) => {
                        if self.static_name_substitutions.is_empty()
                            && self.scoped_arguments.is_empty()
                        {
                            length.clone()
                        } else {
                            let name_str = name.as_str(other);
                            exact_substitution(
                                self.static_name_substitutions,
                                name.source_span(),
                                name_str,
                            )
                            .map(|&actual| crate::types::FixedArrayLength::Expression(actual))
                            .or_else(|| {
                                let actual = self
                                    .scoped_arguments
                                    .iter()
                                    .find(|argument| argument.binder.as_ref() == name_str)?
                                    .ty;
                                if let TypeReferenceNode::Named(value) =
                                    self.type_references.type_reference(actual)
                                    && let Ok(length) = value.as_str(&**self).parse()
                                {
                                    return Some(crate::types::FixedArrayLength::Literal(length));
                                }
                                Some(crate::types::FixedArrayLength::Expression(actual))
                            })
                            .unwrap_or_else(|| length.clone())
                        }
                    }
                    length @ crate::types::FixedArrayLength::Literal(_)
                    | length @ crate::types::FixedArrayLength::ConstCall(_) => length.clone(),
                };
                self.type_references
                    .insert_fixed_array(element_type, length)
            }
            TypeReferenceNode::Slice { element_type } => {
                let element_type = self.copy_type_reference_handle(other, *element_type);
                self.type_references.insert_slice(element_type)
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let arguments = self.copy_type_reference_handle_span(other, *arguments);
                let lifetime_arguments = lifetime_arguments
                    .iter()
                    .map(|name| self.copied_lifetime(other, name))
                    .collect();
                self.type_references.insert(TypeReferenceNode::Generic {
                    base_name: base_name.clone(),
                    lifetime_arguments,
                    arguments,
                })
            }
            TypeReferenceNode::StaticSelection(selection) => {
                let selection = self.copy_static_machine_argument(other, selection);
                self.type_references
                    .insert(TypeReferenceNode::StaticSelection(std::sync::Arc::new(
                        selection,
                    )))
            }
            TypeReferenceNode::ConstructorCarrier(selection) => {
                let selection = self.copy_static_machine_argument(other, selection);
                self.type_references
                    .insert(TypeReferenceNode::ConstructorCarrier(std::sync::Arc::new(
                        selection,
                    )))
            }
            TypeReferenceNode::Callable { signature } => {
                let signature =
                    self.copy_state_signature(other, other.items.state_signature(*signature));
                let signature = self.items.insert_state_signature(&signature);
                self.type_references
                    .insert(TypeReferenceNode::Callable { signature })
            }
            TypeReferenceNode::ConstExpression(expression) => {
                let expression = self.copy_expression_handle(other, *expression);
                self.type_references
                    .insert(TypeReferenceNode::ConstExpression(expression))
            }
            TypeReferenceNode::Named(name) => self.type_references.insert_named(name.clone()),
            TypeReferenceNode::SomeOpening(name) => self
                .type_references
                .insert(TypeReferenceNode::SomeOpening(name.clone())),
            TypeReferenceNode::Unit => self.type_references.insert_unit(),
        };
        if self.retain_alias_header_role && other.type_references.is_alias_header_reference(handle)
        {
            self.type_references.retain_alias_header_reference(copied);
        }
        for pending in other.type_references.pending_const_arguments(handle) {
            self.type_references
                .retain_pending_const_argument(copied, pending);
        }
        match other.type_references.supplied_operand_owner(handle) {
            Ok(owner) => self
                .type_references
                .retain_supplied_operand_owner(copied, owner),
            Err(_) => self
                .type_references
                .retain_unresolved_supplied_operand_owner(copied),
        }
        let origin = other.type_references.generic_application_origin(handle);
        if let Some(normalization) = other.type_references.const_argument_normalization(handle) {
            self.type_references.retain_const_argument_normalization(
                copied,
                normalization.reference,
                normalization.canonical_result_encoding.clone(),
                other
                    .type_references
                    .const_argument_origins(normalization.selections)
                    .iter()
                    .cloned(),
                other
                    .type_references
                    .const_argument_builtin_operators(normalization.builtin_operators)
                    .iter()
                    .copied(),
            );
            if normalization.authored_expression.is_valid() {
                let expression =
                    self.copy_expression_handle(other, normalization.authored_expression);
                self.type_references
                    .retain_const_argument_expression(copied, expression);
            }
            if normalization.materialized_expression.is_valid() {
                let expression =
                    self.copy_expression_handle(other, normalization.materialized_expression);
                self.type_references
                    .retain_const_argument_materialized_expression(copied, expression);
            }
        }
        if origin.is_valid() {
            let application = self.copy_type_reference_handle(other, origin);
            self.type_references
                .retain_generic_application_origin(copied, application);
        }
        let nested = other.type_references.nested_data_application_origin(handle);
        if nested.is_valid() {
            let application = self.copy_type_reference_handle(other, nested);
            self.type_references
                .retain_nested_data_application_origin(copied, application);
        }
        for origin in other.type_references.type_alias_applications(handle) {
            let application = self.copy_type_reference_handle(other, origin.application);
            self.type_references.retain_type_alias_application(
                crate::types::TypeAliasApplicationOrigin {
                    instance: copied,
                    application,
                    declaration: origin.declaration,
                    definition_references: origin.definition_references.clone(),
                },
            );
        }
        copied
    }

    pub(crate) fn copy_type_reference_handle_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_mapped_span(
            other
                .type_references
                .type_reference_handles(span)
                .iter()
                .copied(),
            |this, handle| this.copy_type_reference_handle(other, handle),
            |this, handle| this.type_references.append_type_reference_handle(handle),
        )
    }

    fn copy_constraint_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<DomainConstraint>,
    ) -> HandleSpan<DomainConstraint> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_mapped_span(
            other.type_references.constraints(span),
            |this, domain| DomainConstraint {
                name: domain.name.clone(),
                arguments: this.copy_type_reference_handle_span(other, domain.arguments),
            },
            |this, constraint| this.type_references.append_constraint(constraint),
        )
    }

    pub(crate) fn copy_expression_handle_list(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.copy_handle_row(
            other,
            other.expressions.expression_handles(span),
            Self::copy_expression_handle,
            |this, first, remaining| {
                this.expressions
                    .insert_expression_handles(row_slots(first, remaining))
            },
            |this, slot, value| this.expressions.set_expression_handle(slot, value),
        )
    }

    fn copy_dispatch_subjects(
        &mut self,
        other: &SyntaxTrees,
        subjects: HandleSpan<ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.copy_handle_row(
            other,
            other.statements.expression_handles(subjects),
            Self::copy_expression_handle,
            |this, first, remaining| {
                this.statements
                    .insert_expression_handles(row_slots(first, remaining))
            },
            |this, slot, value| this.statements.set_expression_handle(slot, value),
        )
    }

    // :ReserveRowBeforeRecurse
    fn copy_handle_row<T: Copy>(
        &mut self,
        other: &SyntaxTrees,
        source: &[T],
        copy: impl Fn(&mut Self, &SyntaxTrees, T) -> T,
        insert_row: impl FnOnce(&mut Self, T, usize) -> HandleSpan<T>,
        set: impl Fn(&mut Self, Handle<T>, T),
    ) -> HandleSpan<T> {
        let Some((&first, remaining)) = source.split_first() else {
            return HandleSpan::empty();
        };
        let first = copy(self, other, first);
        let copied = insert_row(self, first, remaining.len());
        for (&handle, slot) in remaining.iter().zip(copied.handles().skip(1)) {
            let value = copy(self, other, handle);
            set(self, slot, value);
        }
        copied
    }

    fn copy_match_captures(
        &mut self,
        other: &SyntaxTrees,
        dispatch: TableMatchExpression,
    ) -> HandleSpan<Handle<MatchSubjectCapture>> {
        self.copy_handle_row(
            other,
            other.expressions.match_captures(dispatch),
            Self::copy_match_subject,
            |this, first, remaining| {
                this.expressions
                    .insert_match_captures(row_slots(first, remaining))
            },
            |this, slot, capture| this.expressions.set_match_capture(slot, capture),
        )
    }

    fn copy_match_subject(
        &mut self,
        other: &SyntaxTrees,
        capture: Handle<MatchSubjectCapture>,
    ) -> Handle<MatchSubjectCapture> {
        self.copy_capture(other, capture, Handle::invalid())
    }

    fn copy_capture(
        &mut self,
        other: &SyntaxTrees,
        capture: Handle<MatchSubjectCapture>,
        dispatch_subject_slot: Handle<ExpressionHandle>,
    ) -> Handle<MatchSubjectCapture> {
        if !capture.is_valid() {
            return Handle::invalid();
        }
        let position = capture.arena_index() as usize;
        if let Some((source, copied)) = self.match_subject_copies.get(position)
            && *source == capture
        {
            return *copied;
        }
        let captured = other.expressions.match_subject(capture);
        // Inside a `Dispatch` statement, bind directly to the already-copied
        // dispatch subject slot so the arm's capture and subject stay paired.
        let subject = if dispatch_subject_slot.is_valid() {
            self.statements.expression_handle(dispatch_subject_slot)
        } else {
            self.copy_expression_handle(other, captured.subject)
        };
        let copied = match captured.purpose {
            crate::expression::SubjectCapturePurpose::Match => {
                self.expressions.insert_match_subject(subject)
            }
            crate::expression::SubjectCapturePurpose::Transition => {
                self.expressions.insert_transition_subject(subject)
            }
        };
        if self.match_subject_copies.len() <= position {
            self.match_subject_copies
                .resize(position + 1, (Handle::invalid(), Handle::invalid()));
        }
        self.match_subject_copies[position] = (capture, copied);
        copied
    }

    /// One pattern's field roster, for a dispatch arm or a record
    /// pattern's marker local alike.
    fn copy_match_fields(
        &mut self,
        other: &SyntaxTrees,
        fields: HandleSpan<TableMatchField>,
    ) -> HandleSpan<TableMatchField> {
        if fields.is_empty() {
            return HandleSpan::empty();
        }
        // :ReserveRowBeforeRecurse
        // An equality operand can itself copy a pattern, so we append the whole
        // row first and update equality handles after recursing.
        let source = other.expressions.match_fields(fields);
        let copied = self.expressions.insert_match_fields(source.iter().cloned());
        for (field, destination) in source.iter().zip(copied.handles()) {
            if let MatchFieldAction::Equal(value) = field.action {
                let value = self.copy_expression_handle(other, value);
                self.expressions
                    .set_match_field_equality(destination, value);
            }
        }
        copied
    }

    fn copy_match_pattern(&mut self, other: &SyntaxTrees, pattern: MatchPattern) -> MatchPattern {
        match pattern {
            MatchPattern::Wildcard => MatchPattern::Wildcard,
            MatchPattern::Value(value) => {
                MatchPattern::Value(self.copy_expression_handle(other, value))
            }
            MatchPattern::Destructure(pattern) => {
                MatchPattern::Destructure(self.copy_destructure_pattern(other, pattern))
            }
        }
    }

    fn copy_match_patterns(
        &mut self,
        other: &SyntaxTrees,
        patterns: HandleSpan<MatchPattern>,
    ) -> HandleSpan<MatchPattern> {
        let Some((&first, remaining)) = other.expressions.match_patterns(patterns).split_first()
        else {
            return HandleSpan::empty();
        };
        let first = self.copy_match_pattern(other, first);
        let copied = self
            .expressions
            .insert_match_patterns(row_slots(first, remaining.len()));
        for (&pattern, slot) in remaining.iter().zip(copied.handles().skip(1)) {
            if !matches!(pattern, MatchPattern::Wildcard) {
                let pattern = self.copy_match_pattern(other, pattern);
                self.expressions.set_match_pattern(slot, pattern);
            }
        }
        copied
    }

    fn copy_match_arm(&mut self, other: &SyntaxTrees, arm: &TableMatchArm) -> TableMatchArm {
        TableMatchArm {
            patterns: self.copy_match_patterns(other, arm.patterns),
            guard: self.copy_expression_handle(other, arm.guard),
            value: self.copy_expression_handle(other, arm.value),
            source_span: arm.source_span,
        }
    }

    fn copy_match_arms(
        &mut self,
        other: &SyntaxTrees,
        arms: HandleSpan<TableMatchArm>,
    ) -> HandleSpan<TableMatchArm> {
        let Some((first, remaining)) = other.expressions.match_arms(arms).split_first() else {
            return HandleSpan::empty();
        };
        let first = self.copy_match_arm(other, first);
        let copied = self
            .expressions
            .insert_match_arms(row_slots(first, remaining.len()));
        for (arm, slot) in remaining.iter().zip(copied.handles().skip(1)) {
            let arm = self.copy_match_arm(other, arm);
            self.expressions.set_match_arm(slot, arm);
        }
        copied
    }

    fn copy_destructure_pattern(
        &mut self,
        other: &SyntaxTrees,
        pattern: TableDestructurePattern,
    ) -> TableDestructurePattern {
        let head = self.copy_expression_handle(other, pattern.head);
        let fields = self.copy_match_fields(other, pattern.fields);
        let guard = self.copy_expression_handle(other, pattern.guard);
        let proof_selectors = if pattern.proof_selectors.is_empty() {
            HandleSpan::empty()
        } else {
            self.statements.insert_outcome_proof_selectors(
                other
                    .statements
                    .outcome_proof_selectors(pattern.proof_selectors)
                    .iter()
                    .cloned(),
            )
        };
        TableDestructurePattern {
            subject_binding: self.copy_expression_handle(other, pattern.subject_binding),
            application_type: self.copy_type_reference_handle(other, pattern.application_type),
            head,
            fields,
            has_rest: pattern.has_rest,
            guard,
            proof_selectors,
        }
    }

    pub(crate) fn copy_expression_handle(
        &mut self,
        other: &SyntaxTrees,
        handle: ExpressionHandle,
    ) -> ExpressionHandle {
        if !handle.is_valid() {
            return ExpressionHandle::invalid();
        }

        if let Some((_, actual)) = self
            .expression_substitutions
            .iter()
            .find(|(source, _)| *source == handle)
        {
            return *actual;
        }

        let source_position = handle.arena_index() as usize;
        if let Some((source, copied)) = self.expression_copies.get(source_position)
            && *source == handle
        {
            return *copied;
        }

        let expression = match other.expressions.expression(handle) {
            ExpressionNode::Match(dispatch) => {
                let subjects = self.copy_match_captures(other, *dispatch);
                let arms = self.copy_match_arms(other, dispatch.arms);
                ExpressionNode::Match(TableMatchExpression { subjects, arms })
            }
            ExpressionNode::Block(block) => {
                ExpressionNode::Block(self.copy_block_expression(other, *block))
            }
            ExpressionNode::SavedSubject(saved) => {
                ExpressionNode::SavedSubject(TableSavedSubject {
                    component: saved.component,
                    capture: self.copy_match_subject(other, saved.capture),
                    pattern_head: self.copy_expression_handle(other, saved.pattern_head),
                })
            }
            ExpressionNode::ArrayLiteral(values) => {
                ExpressionNode::ArrayLiteral(self.copy_expression_handle_list(other, *values))
            }
            ExpressionNode::Atomic(atomic) => ExpressionNode::Atomic(TableAtomicExpression {
                value: self.copy_expression_handle(other, atomic.value),
                result: if atomic.result.is_valid() {
                    self.copy_expression_handle(other, atomic.result)
                } else {
                    ExpressionHandle::invalid()
                },
                ordering: atomic.ordering,
                result_custody: atomic.result_custody,
            }),
            ExpressionNode::Binary(binary) => ExpressionNode::Binary(TableBinaryExpression {
                policy: binary.policy,
                negation: binary.negation,
                left: self.copy_expression_handle(other, binary.left),
                operator: binary.operator,
                right: self.copy_expression_handle(other, binary.right),
            }),
            ExpressionNode::Boolean(value) => ExpressionNode::Boolean(*value),
            ExpressionNode::Cast(cast_handle) => {
                let cast = other.expressions.cast(*cast_handle);
                let copied = TableCastExpression {
                    value: self.copy_expression_handle(other, cast.value),
                    target_type: self.copy_type_reference_handle(other, cast.target_type),
                    target_label: self.copy_expression_identifier_span(other, cast.target_label),
                    domain: cast.domain,
                    semantic_domain: self
                        .copy_expression_identifier_span(other, cast.semantic_domain),
                    semantic_domain_arguments: self
                        .copy_type_reference_handle_span(other, cast.semantic_domain_arguments),
                    form: cast.form,
                };
                ExpressionNode::Cast(self.expressions.insert_cast(copied))
            }
            ExpressionNode::Call(call) => {
                ExpressionNode::Call(std::sync::Arc::new(TableCallExpression {
                    callee: self.copy_expression_handle(other, call.callee),
                    target_is_static: call.target_is_static,
                    is_runtime_invoke: call.is_runtime_invoke,
                    receiver: self.copy_expression_handle(other, call.receiver),
                    target: call.target.clone(),
                    lifetime_arguments: call.lifetime_arguments.clone(),
                    machine_arguments: if call.machine_arguments.is_empty() {
                        std::sync::Arc::clone(&call.machine_arguments)
                    } else {
                        call.machine_arguments
                            .iter()
                            .map(|argument| self.copy_static_machine_argument(other, argument))
                            .collect()
                    },
                    arguments: self.copy_expression_handle_list(other, call.arguments),
                    evidence_arguments: self
                        .copy_expression_identifier_span(other, call.evidence_arguments),
                    operational_acknowledgement: call.operational_acknowledgement,
                }))
            }
            ExpressionNode::Float(value) => ExpressionNode::Float(value.clone()),
            ExpressionNode::UndeterminedNaN(format) => ExpressionNode::UndeterminedNaN(*format),
            ExpressionNode::Indexed(indexed) => ExpressionNode::Indexed(TableIndexedExpression {
                collection: self.copy_expression_handle(other, indexed.collection),
                index: self.copy_expression_handle(other, indexed.index),
            }),
            ExpressionNode::Integer(value) => ExpressionNode::Integer(value.clone()),
            ExpressionNode::Membership(membership_handle) => {
                let membership = other.expressions.membership(*membership_handle);
                let copied = TableMembershipExpression {
                    value: self.copy_expression_handle(other, membership.value),
                    domain: self.copy_expression_identifier_span(other, membership.domain),
                    domain_arguments: self
                        .copy_type_reference_handle_span(other, membership.domain_arguments),
                };
                ExpressionNode::Membership(self.expressions.insert_membership(copied))
            }
            ExpressionNode::Member(member_handle) => {
                let member = other.expressions.member(*member_handle);
                let copied = TableMemberExpression {
                    receiver: self.copy_expression_handle(other, member.receiver),
                    access_source_span: member.access_source_span,
                    qualifier: member.qualifier.clone(),
                    member: member.member.clone(),
                    position: member.position,
                    case_variant: member.case_variant.clone(),
                };
                ExpressionNode::Member(self.expressions.insert_member(copied))
            }
            ExpressionNode::Borrow(expression) => ExpressionNode::Borrow(TableBorrowExpression {
                target: self.copy_expression_handle(other, expression.target),
                access: expression.access,
            }),
            ExpressionNode::Name {
                members: path,
                application: path_application,
            } => {
                let application = if path_application.is_some() {
                    let mut selection = StaticMachineArgument {
                        application: path_application.clone(),
                        ..Default::default()
                    };
                    self.remap_static_machine_argument(other, &mut selection);
                    selection.application
                } else {
                    None
                };
                ExpressionNode::Name {
                    members: self.copy_expression_identifier_span(other, *path),
                    application,
                }
            }
            ExpressionNode::Range(range) => ExpressionNode::Range(TableRangeExpression {
                start: self.copy_expression_handle(other, range.start),
                end: self.copy_expression_handle(other, range.end),
                end_inclusive: range.end_inclusive,
            }),
            ExpressionNode::RequirementBinding(binding) => {
                let machine = self.copy_expression_handle(other, binding.machine);
                ExpressionNode::RequirementBinding(std::sync::Arc::new(
                    crate::expression::TableRequirementBinding {
                        machine,
                        trait_name: binding.trait_name.clone(),
                        trait_lifetime_arguments: binding.trait_lifetime_arguments.clone(),
                        trait_arguments: self
                            .copy_type_reference_handle_span(other, binding.trait_arguments),
                        requirement: binding.requirement.clone(),
                    },
                ))
            }
            ExpressionNode::StructLiteral(literal_handle) => {
                let struct_literal = other.expressions.struct_literal(*literal_handle);
                let copied = TableStructLiteral {
                    zero_omitted_fields: struct_literal.zero_omitted_fields,
                    application_type: self
                        .copy_type_reference_handle(other, struct_literal.application_type),
                    constructor_name: struct_literal.constructor_name.clone(),
                    fields: self.copy_struct_field_span(other, struct_literal.fields),
                };
                ExpressionNode::StructLiteral(self.expressions.insert_struct_literal(copied))
            }
            ExpressionNode::String(value) => ExpressionNode::String(value.clone()),
            ExpressionNode::Unary(unary) => {
                let operand = self.copy_expression_handle(other, unary.operand);
                ExpressionNode::Unary(TableUnaryExpression {
                    operator: unary.operator,
                    operand,
                })
            }
            ExpressionNode::ZeroValue(type_reference) => {
                ExpressionNode::ZeroValue(self.copy_type_reference_handle(other, *type_reference))
            }
            ExpressionNode::TypeExpression(type_reference) => ExpressionNode::TypeExpression(
                self.copy_type_reference_handle(other, *type_reference),
            ),
        };

        let source_span = other.expressions.source_span(handle);
        let copied = self.expressions.insert(expression);
        self.expressions.set_source_span(copied, source_span);
        if self.expression_copies.len() <= source_position {
            self.expression_copies.resize(
                source_position + 1,
                (ExpressionHandle::invalid(), ExpressionHandle::invalid()),
            );
        }
        self.expression_copies[source_position] = (handle, copied);
        copied
    }

    fn copy_struct_field_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<TableStructLiteralField>,
    ) -> HandleSpan<TableStructLiteralField> {
        let Some((first, remaining)) = other.expressions.struct_fields(span).split_first() else {
            return HandleSpan::empty();
        };
        let first = TableStructLiteralField {
            value: self.copy_expression_handle(other, first.value),
            ..first.clone()
        };
        // :ReserveRowBeforeRecurse
        // A field value can append another struct literal's fields, so we reserve
        // the outer row with its authored names before descending into values.
        let pending = remaining.iter().map(|field| TableStructLiteralField {
            value: ExpressionHandle::invalid(),
            ..field.clone()
        });
        let copied = self
            .expressions
            .insert_struct_fields(std::iter::once(first).chain(pending));
        for (field, slot) in remaining.iter().zip(copied.handles().skip(1)) {
            let value = self.copy_expression_handle(other, field.value);
            self.expressions.set_struct_field_value(slot, value);
        }
        copied
    }

    pub(crate) fn copy_item_identifier_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<Identifier>,
    ) -> HandleSpan<Identifier> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_span(
            other.items.identifier_path_members(span).iter().cloned(),
            |this, member| this.items.append_identifier_path_member(member),
        )
    }

    fn copy_expression_identifier_span(
        &mut self,
        other: &SyntaxTrees,
        span: HandleSpan<Identifier>,
    ) -> HandleSpan<Identifier> {
        if span.is_empty() {
            return HandleSpan::empty();
        }
        self.copy_span(
            other
                .expressions
                .identifier_path_members(span)
                .iter()
                .cloned(),
            |this, member| this.expressions.append_identifier_path_member(member),
        )
    }

    pub(crate) fn copy_mapped_span<S, T>(
        &mut self,
        values: impl IntoIterator<Item = S>,
        mut map: impl FnMut(&mut Self, S) -> T,
        mut append: impl FnMut(&mut Self, T) -> Handle<T>,
    ) -> HandleSpan<T> {
        let mapped = values
            .into_iter()
            .map(|value| map(self, value))
            .collect::<Vec<_>>();
        let mut span = HandleSpan::empty();
        for value in mapped {
            span.push_contiguous(append(self, value));
        }
        span
    }

    pub(crate) fn copy_span<T>(
        &mut self,
        values: impl IntoIterator<Item = T>,
        mut append: impl FnMut(&mut Self, T) -> Handle<T>,
    ) -> HandleSpan<T> {
        let mut span = HandleSpan::empty();
        for value in values {
            span.push_contiguous(append(self, value));
        }
        span
    }
}
