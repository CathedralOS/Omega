use crate::source_state::domain::ProofFact;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::statement::*;
use crate::source_state::{TypedTreeTables, remapped};
use arena::{Handle, HandleSpan};
impl TypedTreeTables {
    pub fn copy_statement_nodes_with_type_expressions(
        &mut self,
        source_tables: &crate::source_state::TypedTreeTables,
        statements: HandleSpan<StatementNode>,
        expressions: &mut Vec<crate::source_state::types::TypeExpressionCopy>,
    ) -> HandleSpan<StatementNode> {
        if statements.is_empty() {
            return HandleSpan::empty();
        }
        let source = &source_tables.statement_table;
        let mut copied = Vec::with_capacity(statements.len());
        let mut assembly_blocks = Vec::new();
        let mut operand_captures = Vec::new();

        for (source_handle, statement) in statements.handles().zip(source.statements(statements)) {
            let statement = match statement {
                StatementNode::Assembly(AssemblyControlPoint::Entry(handle)) => {
                    let target = self.statement_table.copy_assembly_from(source, *handle);
                    let source_primitives = source.assembly(*handle).primitives;
                    let primitives = if source_primitives.is_empty() {
                        HandleSpan::empty()
                    } else {
                        let primitives: Vec<_> = source
                            .expression_handles(source_primitives)
                            .iter()
                            .map(|expression| {
                                self.expression_table
                                    .copy_from(&source_tables.expression_table, *expression)
                            })
                            .collect();
                        self.statement_table.insert_expression_handles(primitives)
                    };
                    self.statement_table.assembly_mut(target).primitives = primitives;
                    let mut scratch = self.statement_table.assembly(target).scratch;
                    for expression in &mut scratch {
                        if expression.is_valid() {
                            *expression = self
                                .expression_table
                                .copy_from(&source_tables.expression_table, *expression);
                        }
                    }
                    self.statement_table.assembly_mut(target).scratch = scratch;
                    assembly_blocks.extend(
                        source
                            .assembly(*handle)
                            .blocks
                            .handles()
                            .zip(self.statement_table.assembly(target).blocks.handles()),
                    );
                    StatementNode::Assembly(AssemblyControlPoint::Entry(target))
                }
                StatementNode::Assembly(AssemblyControlPoint::Label(handle)) => {
                    let target = assembly_blocks
                        .iter()
                        .find(|(source, _)| source == handle)
                        .map(|(_, target)| *target)
                        .expect("assembly window copying includes its owning header");
                    StatementNode::Assembly(AssemblyControlPoint::Label(target))
                }
                StatementNode::AssemblyFact(fact) => {
                    StatementNode::AssemblyFact(TableAssemblyFact {
                        kind: fact.kind,
                        fact: self.copy_proof_fact_from(source_tables, fact.fact),
                    })
                }
                StatementNode::Assignment(assignment) => {
                    StatementNode::Assignment(TableAssignment {
                        target: self
                            .expression_table
                            .copy_from(&source_tables.expression_table, assignment.target),
                        value: self
                            .expression_table
                            .copy_from(&source_tables.expression_table, assignment.value),
                    })
                }
                StatementNode::Call(call) => {
                    let receiver = if call.receiver.is_empty() {
                        HandleSpan::empty()
                    } else {
                        self.statement_table
                            .name_path_members
                            .insert_many(source.name_path_members(call.receiver).iter().cloned())
                    };
                    let (arguments, captures, authored_machine_application) =
                        self.expression_table.copy_call_operands_from(
                            &source_tables.expression_table,
                            source.expression_handles(call.arguments),
                            call.authored_machine_application,
                        );
                    let arguments = if arguments.is_empty() {
                        HandleSpan::empty()
                    } else {
                        self.statement_table.insert_expression_handles(
                            self.expression_table
                                .expression_handles(arguments)
                                .iter()
                                .copied(),
                        )
                    };
                    if !captures.is_empty() {
                        operand_captures.push((copied.len(), source_handle, captures));
                    }
                    let reflected_field_origin =
                        call.reflected_field_origin.as_ref().map(|origin| {
                            let query = self
                                .copy_statement_nodes_with_type_expressions(
                                    source_tables,
                                    HandleSpan::from_parts(origin.query, 1),
                                    expressions,
                                )
                                .start();
                            let callback = self.expression_table.copy_static_argument_from(
                                &source_tables.expression_table,
                                &origin.callback,
                            );
                            Box::new(ReflectedFieldCallOrigin { query, callback })
                        });
                    let mut installed_interrupt_operation =
                        call.installed_interrupt_operation.clone();
                    if let Some(request) = &mut installed_interrupt_operation {
                        request.prepared = None;
                        request.registrar = self.expression_table.copy_static_argument_from(
                            &source_tables.expression_table,
                            &request.registrar,
                        );
                        request.timer_slot = self.expression_table.copy_static_argument_from(
                            &source_tables.expression_table,
                            &request.timer_slot,
                        );
                    }
                    let runtime_call = call.runtime_call.as_ref().map(|binding| {
                        self.copy_runtime_callable_binding_from(source_tables, binding, expressions)
                    });
                    StatementNode::Call(Box::new(TableCall {
                        runtime_call,
                        unresolved_name: call.unresolved_name,
                        installed_interrupt_operation,
                        authored_machine_application,
                        static_machine_parameter: call.static_machine_parameter,
                        receiver_root_symbol: call.receiver_root_symbol,
                        receiver_symbol: call.receiver_symbol,
                        target_symbol: call.target_symbol,
                        receiver,
                        target: call.target.clone(),
                        static_requirement_dispatch: call.static_requirement_dispatch.clone(),
                        machine_arguments: call
                            .machine_arguments
                            .iter()
                            .map(|argument| {
                                self.expression_table.copy_static_argument_from(
                                    &source_tables.expression_table,
                                    argument,
                                )
                            })
                            .collect(),
                        arguments,
                        evidence_arguments: call.evidence_arguments.clone(),
                        operational_acknowledgement: call.operational_acknowledgement,
                        discards_result: call.discards_result,
                        source_span: call.source_span,
                        authored_call_selection: call.authored_call_selection,
                        reflected_field_origin,
                    }))
                }
                StatementNode::Evaluate {
                    expression,
                    discards_result,
                } => StatementNode::Evaluate {
                    expression: self
                        .expression_table
                        .copy_from(&source_tables.expression_table, *expression),
                    discards_result: *discards_result,
                },
                StatementNode::Expression(expression) => StatementNode::Expression(
                    self.expression_table
                        .copy_from(&source_tables.expression_table, *expression),
                ),
                StatementNode::LocalData(local) => {
                    let type_reference = local.type_reference.is_valid().then(|| {
                        self.copy_type_reference_with_expressions(
                            source_tables,
                            local.type_reference,
                            expressions,
                        )
                    });
                    let initial_value = local.initial_value.is_valid().then(|| {
                        self.expression_table
                            .copy_from(&source_tables.expression_table, local.initial_value)
                    });
                    let reflected_query_origin = local.reflected_query_origin.map(|query| {
                        self.copy_statement_nodes_with_type_expressions(
                            source_tables,
                            HandleSpan::from_parts(query, 1),
                            expressions,
                        )
                        .start()
                    });
                    StatementNode::LocalData(TableLocalData {
                        role: local.role,
                        symbol: local.symbol,
                        name: local.name.clone(),
                        type_reference: type_reference.unwrap_or_else(
                            crate::source_state::types::TypeReferenceHandle::invalid,
                        ),
                        initial_value: initial_value.unwrap_or_else(ExpressionHandle::invalid),
                        is_mutable: local.is_mutable,
                        type_is_inferred: local.type_is_inferred,
                        is_operand_capture: local.is_operand_capture,
                        relevance: local.relevance,
                        reflected_query_origin,
                        pattern_fields: self.expression_table.copy_pattern_fields_from(
                            &source_tables.expression_table,
                            local.pattern_fields,
                        ),
                        pattern_subject: local.pattern_subject,
                    })
                }
                StatementNode::Transition(transition) => {
                    let target = self.statement_table.copy_transition_target_deep_from(
                        source,
                        &source_tables.expression_table,
                        &mut self.expression_table,
                        transition.target,
                    );
                    let continuation = self.statement_table.copy_transition_target_deep_from(
                        source,
                        &source_tables.expression_table,
                        &mut self.expression_table,
                        transition.continuation,
                    );
                    let guard = match transition.guard {
                        TransitionGuardNode::Always => TransitionGuardNode::Always,
                        TransitionGuardNode::When(guard) => TransitionGuardNode::When(
                            self.expression_table
                                .copy_from(&source_tables.expression_table, guard),
                        ),
                    };
                    let patterns = if transition.patterns.is_empty() {
                        HandleSpan::empty()
                    } else {
                        let patterns = source
                            .transition_patterns(transition.patterns)
                            .iter()
                            .map(|pattern| {
                                self.expression_table.copy_transition_pattern_from(
                                    &source_tables.expression_table,
                                    *pattern,
                                )
                            })
                            .collect::<Vec<_>>();
                        self.statement_table.insert_transition_patterns(patterns)
                    };
                    let proof_selectors = if transition.proof_selectors.is_empty() {
                        HandleSpan::empty()
                    } else {
                        self.statement_table.outcome_proof_selectors.insert_many(
                            source
                                .outcome_proof_selectors(transition.proof_selectors)
                                .iter()
                                .cloned(),
                        )
                    };
                    StatementNode::Transition(TableTransition {
                        patterns,
                        target,
                        continuation,
                        guard,
                        has_row_guard: transition.has_row_guard,
                        subject_count: transition.subject_count,
                        ends_dispatch: transition.ends_dispatch,
                        proof_selectors,
                        exit: transition.exit,
                        source_span: transition.source_span,
                    })
                }
            };
            copied.push(statement);
        }

        let copied = self.statement_table.insert_statements(copied);
        for (position, source, captures) in operand_captures {
            self.expression_table.rebind_statement_operand_captures(
                &captures,
                source,
                copied.handle_at(position as u32),
            );
        }
        // A copied block value still names the source's
        // statements; give it a copy of its own.
        for handle in copied.handles() {
            let statement = self.statement_table.statement(handle);
            if matches!(statement, StatementNode::Assembly(_)) {
                continue;
            }
            for block in self.statement_blocks(statement) {
                let crate::source_state::expression::ExpressionNode::Block(found) =
                    *self.expression_table.expression(block)
                else {
                    continue;
                };
                let statements = self.copy_statement_nodes_with_type_expressions(
                    source_tables,
                    found.statements,
                    expressions,
                );
                if let crate::source_state::expression::ExpressionNode::Block(current) =
                    self.expression_table.expression_mut(block)
                {
                    current.statements = statements;
                }
            }
        }
        copied
    }
    pub fn remap_statement_symbols<'scope>(
        &mut self,
        statements: HandleSpan<StatementNode>,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        if statements.is_empty() {
            return;
        }
        enum RemapWork {
            Skip,
            AssemblyEntry(Handle<AssemblyControlFlow>),
            AssemblyFact(Handle<ProofFact>),
            Assignment(ExpressionHandle, ExpressionHandle),
            Call {
                runtime_call: Option<crate::source_state::callable_values::RuntimeCallBinding>,
                authored_machine_application:
                    crate::source_state::static_applications::StaticMachineApplicationHandle,
                arguments: HandleSpan<ExpressionHandle>,
            },
            Expression(ExpressionHandle),
            LocalData {
                reflected_query_origin: Option<StatementHandle>,
                type_reference: crate::source_state::types::TypeReferenceHandle,
                initial_value: ExpressionHandle,
                pattern_fields: HandleSpan<crate::source_state::expression::TableMatchField>,
            },
            Transition {
                patterns: HandleSpan<TransitionPattern>,
                target: TransitionTargetHandle,
                continuation: TransitionTargetHandle,
                guard: TransitionGuardNode,
            },
        }
        let symbols = symbols.into();
        for handle in statements.handles() {
            let work = match self.statement_table.statement(handle) {
                StatementNode::Assembly(AssemblyControlPoint::Entry(graph)) => {
                    RemapWork::AssemblyEntry(*graph)
                }
                StatementNode::Assembly(AssemblyControlPoint::Label(_)) => RemapWork::Skip,
                StatementNode::AssemblyFact(fact) => RemapWork::AssemblyFact(fact.fact),
                StatementNode::Assignment(assignment) => {
                    RemapWork::Assignment(assignment.target, assignment.value)
                }
                StatementNode::Call(call) => RemapWork::Call {
                    runtime_call: call.runtime_call,
                    authored_machine_application: call.authored_machine_application,
                    arguments: call.arguments,
                },
                StatementNode::Expression(expression)
                | StatementNode::Evaluate { expression, .. } => RemapWork::Expression(*expression),
                StatementNode::LocalData(local) => RemapWork::LocalData {
                    reflected_query_origin: local.reflected_query_origin,
                    type_reference: local.type_reference,
                    initial_value: local.initial_value,
                    pattern_fields: local.pattern_fields,
                },
                StatementNode::Transition(transition) => RemapWork::Transition {
                    patterns: transition.patterns,
                    target: transition.target,
                    continuation: transition.continuation,
                    guard: transition.guard,
                },
            };
            match work {
                RemapWork::Skip => continue,
                RemapWork::AssemblyEntry(graph) => {
                    let primitives_span = self.statement_table.assembly(graph).primitives;
                    for offset in 0..primitives_span.len() {
                        let expression =
                            self.statement_table.expression_handles(primitives_span)[offset];
                        self.expression_table.remap_symbols_in(expression, symbols);
                    }
                    for expression in self.statement_table.assembly(graph).scratch {
                        if expression.is_valid() {
                            self.expression_table.remap_symbols_in(expression, symbols);
                        }
                    }
                    continue;
                }
                RemapWork::AssemblyFact(fact) => {
                    self.remap_proof_fact_symbols(fact, symbols);
                }
                RemapWork::Assignment(target, value) => {
                    self.expression_table.remap_symbols_in(target, symbols);
                    self.expression_table.remap_symbols_in(value, symbols);
                }
                RemapWork::Call {
                    runtime_call,
                    authored_machine_application,
                    arguments,
                } => {
                    if let Some(binding) = &runtime_call {
                        self.remap_runtime_callable_binding_symbols_in(binding, symbols);
                    }
                    let mut reflected_field_origin = self
                        .statement_table
                        .call_mut(handle)
                        .expect("validated call statement")
                        .reflected_field_origin
                        .take();
                    if let Some(origin) = &mut reflected_field_origin {
                        self.remap_statement_symbols(
                            HandleSpan::from_parts(origin.query, 1),
                            symbols,
                        );
                        self.expression_table.remap_static_argument_symbols(
                            &mut origin.callback,
                            symbols.authored(),
                        );
                    }
                    self.expression_table
                        .remap_static_application(authored_machine_application, symbols);
                    for offset in 0..arguments.len() {
                        let argument = self.statement_table.expression_handles(arguments)[offset];
                        self.expression_table.remap_symbols_in(argument, symbols);
                    }
                    let current = self
                        .statement_table
                        .call_mut(handle)
                        .expect("validated call statement");
                    current.receiver_symbol = remapped(current.receiver_symbol, symbols);
                    current.receiver_root_symbol = remapped(current.receiver_root_symbol, symbols);
                    current.target_symbol = remapped(current.target_symbol, symbols);
                    let mut request = current.installed_interrupt_operation.take();
                    if let Some(request) = &mut request {
                        request.prepared = None;
                        request.registrar_trait = remapped(request.registrar_trait, symbols);
                        self.expression_table.remap_static_argument_symbols(
                            &mut request.registrar,
                            symbols.execution(),
                        );
                        self.expression_table.remap_static_argument_symbols(
                            &mut request.timer_slot,
                            symbols.execution(),
                        );
                    }
                    let mut machine_arguments = std::mem::take(
                        &mut self
                            .statement_table
                            .call_mut(handle)
                            .expect("validated call statement")
                            .machine_arguments,
                    );
                    for argument in &mut machine_arguments {
                        self.expression_table
                            .remap_static_argument_symbols(argument, symbols.execution());
                    }
                    let current = self
                        .statement_table
                        .call_mut(handle)
                        .expect("validated call statement");
                    current.machine_arguments = machine_arguments;
                    current.installed_interrupt_operation = request;
                    current.reflected_field_origin = reflected_field_origin;
                }
                RemapWork::Expression(expression) => {
                    self.expression_table.remap_symbols_in(expression, symbols);
                }
                RemapWork::LocalData {
                    reflected_query_origin,
                    type_reference,
                    initial_value,
                    pattern_fields,
                } => {
                    if let Some(query) = reflected_query_origin {
                        self.remap_statement_symbols(HandleSpan::from_parts(query, 1), symbols);
                    }
                    self.remap_type_reference_symbols_in(type_reference, symbols);
                    self.expression_table
                        .remap_symbols_in(initial_value, symbols);
                    // A resolved record pattern names its record
                    // and fields by symbol, as an arm's pattern does.
                    for row in pattern_fields.handles() {
                        let row = self.expression_table.match_field_mut(row);
                        if row.field_symbol.is_valid() {
                            row.field_symbol = remapped(row.field_symbol, symbols);
                        }
                    }
                    let mut statement = self.statement_table.statement_mut(handle);
                    let StatementNode::LocalData(current) = &mut *statement else {
                        unreachable!();
                    };
                    current.symbol = remapped(current.symbol, symbols);
                    if current.pattern_subject.is_valid() {
                        current.pattern_subject = remapped(current.pattern_subject, symbols);
                    }
                }
                RemapWork::Transition {
                    patterns,
                    target,
                    continuation,
                    guard,
                } => {
                    for offset in 0..patterns.len() {
                        let retained = self.statement_table.transition_patterns(patterns)[offset];
                        self.expression_table
                            .remap_symbols_in(retained.subject, symbols);
                        for expression in [
                            retained.pattern.head,
                            retained.pattern.guard,
                            retained.pattern.condition,
                        ] {
                            self.expression_table.remap_symbols_in(expression, symbols);
                        }
                        for field_handle in retained.pattern.fields.handles() {
                            let equal_value = {
                                let field = self.expression_table.match_field_mut(field_handle);
                                field.field_symbol = remapped(field.field_symbol, symbols);
                                match field.action {
                                    crate::source_state::expression::MatchFieldAction::Equal(
                                        value,
                                    ) => Some(value),
                                    _ => None,
                                }
                            };
                            if let Some(value) = equal_value {
                                self.expression_table.remap_symbols_in(value, symbols);
                            }
                        }
                    }

                    self.statement_table.remap_transition_target_symbols(
                        target,
                        &mut self.expression_table,
                        symbols,
                    );
                    self.statement_table.remap_transition_target_symbols(
                        continuation,
                        &mut self.expression_table,
                        symbols,
                    );
                    if let TransitionGuardNode::When(guard) = guard {
                        self.expression_table.remap_symbols_in(guard, symbols);
                    }
                }
            }
            for block in self.statement_blocks(self.statement_table.statement(handle)) {
                if let crate::source_state::expression::ExpressionNode::Block(found) =
                    *self.expression_table.expression(block)
                {
                    self.remap_statement_symbols(found.statements, symbols);
                }
            }
        }
    }
    pub fn try_visit_expression_roots(
        &self,
        statement: &StatementNode,
        mut visit: impl FnMut(StatementRootRole, ExpressionHandle) -> std::ops::ControlFlow<()>,
    ) -> std::ops::ControlFlow<()> {
        use StatementRootRole as Role;
        match statement {
            StatementNode::Assembly(_) => {}
            StatementNode::AssemblyFact(fact) => {
                for &expression in self.proof_fact_expression_roots(fact.fact) {
                    visit(Role::AssemblyFact, expression)?;
                }
            }
            StatementNode::Assignment(assignment) => {
                visit(Role::AssignmentTarget, assignment.target)?;
                visit(Role::AssignmentValue, assignment.value)?;
            }
            StatementNode::Call(call) => {
                if let Some(binding) = call.runtime_call {
                    visit(Role::CallCallee, binding.callee)?;
                }
                for &argument in self.statement_table.expression_handles(call.arguments) {
                    visit(Role::CallArgument, argument)?;
                }
            }
            StatementNode::Expression(expression) | StatementNode::Evaluate { expression, .. } => {
                visit(Role::Expression, *expression)?;
            }
            StatementNode::LocalData(local) => {
                if local.role != language_core::LocalBindingRole::AtomicObservedResult {
                    visit(Role::LocalInitializer, local.initial_value)?;
                }
            }
            StatementNode::Transition(transition) => {
                if let TransitionGuardNode::When(guard) = transition.guard {
                    visit(Role::TransitionGuard, guard)?;
                }
                for target in [transition.target, transition.continuation] {
                    if !self.statement_table.transition_target_is_valid(target) {
                        continue;
                    }
                    match self.statement_table.transition_target(target) {
                        TransitionTargetNode::Named { arguments, .. } => {
                            for &argument in self.statement_table.expression_handles(*arguments) {
                                visit(Role::TransitionArgument, argument)?;
                            }
                        }
                        TransitionTargetNode::Value(value) => {
                            visit(Role::TransitionValue, *value)?;
                        }
                        TransitionTargetNode::Terminal => {}
                    }
                }
            }
        }
        std::ops::ControlFlow::Continue(())
    }

    pub fn visit_expression_roots(
        &self,
        statement: &StatementNode,
        mut visit: impl FnMut(StatementRootRole, ExpressionHandle),
    ) {
        let _ = self.try_visit_expression_roots(statement, |role, expression| {
            visit(role, expression);
            std::ops::ControlFlow::Continue(())
        });
    }

    pub fn expression_roots(
        &self,
        statement: &StatementNode,
    ) -> Vec<(StatementRootRole, ExpressionHandle)> {
        let mut roots = Vec::new();
        self.visit_expression_roots(statement, |role, expression| {
            roots.push((role, expression));
        });
        roots
    }

    pub fn proof_fact_expression_roots(&self, handle: Handle<ProofFact>) -> &[ExpressionHandle] {
        match self.proof_facts.get(handle) {
            ProofFact::Expression(expression) => std::slice::from_ref(expression),
            ProofFact::Membership(membership) => std::slice::from_ref(&membership.value),
            ProofFact::Proposition(application) => self
                .expression_table
                .expression_handles(application.arguments),
        }
    }
    fn copy_proof_fact_from(
        &mut self,
        source: &TypedTreeTables,
        handle: Handle<ProofFact>,
    ) -> Handle<ProofFact> {
        let mut fact = source.proof_facts.get(handle).clone();
        match &mut fact {
            ProofFact::Expression(expression) => {
                *expression = self
                    .expression_table
                    .copy_from(&source.expression_table, *expression)
            }
            ProofFact::Membership(membership) => {
                membership.value = self
                    .expression_table
                    .copy_from(&source.expression_table, membership.value);
                membership.domain = if membership.domain.is_empty() {
                    HandleSpan::empty()
                } else {
                    self.domain_path_members.insert_many(
                        source
                            .domain_path_members
                            .span_or_empty(membership.domain)
                            .iter()
                            .cloned(),
                    )
                };
                membership.domain_arguments = if membership.domain_arguments.is_empty() {
                    HandleSpan::empty()
                } else {
                    let arguments = source
                        .type_reference_table
                        .type_reference_handles(membership.domain_arguments)
                        .iter()
                        .map(|argument| self.copy_type_reference_from(source, *argument))
                        .collect::<Vec<_>>();
                    self.type_reference_table
                        .insert_type_reference_handles(arguments)
                };
            }
            ProofFact::Proposition(application) => {
                application.arguments = if application.arguments.is_empty() {
                    HandleSpan::empty()
                } else {
                    let arguments = source
                        .expression_table
                        .expression_handles(application.arguments)
                        .iter()
                        .map(|argument| {
                            self.expression_table
                                .copy_from(&source.expression_table, *argument)
                        })
                        .collect::<Vec<_>>();
                    self.expression_table.insert_expression_handles(arguments)
                };
            }
        }
        let copied = self.proof_facts.insert(fact);
        let source_index = crate::source_state::proof_fact_source_span_index(handle);
        if let Some(Some(span)) = source.proof_fact_source_spans.get(source_index) {
            let index = crate::source_state::proof_fact_source_span_index(copied);
            self.proof_fact_source_spans
                .resize(self.proof_fact_source_spans.len().max(index + 1), None);
            self.proof_fact_source_spans[index] = Some(*span);
        }
        copied
    }
    fn remap_proof_fact_symbols(
        &mut self,
        handle: Handle<ProofFact>,
        symbols: crate::source_state::SymbolRebinding<'_>,
    ) {
        let mut membership_domain_arguments = HandleSpan::empty();
        match self.proof_facts.get_mut(handle) {
            ProofFact::Expression(expression) => {
                let expression = *expression;
                self.expression_table.remap_symbols_in(expression, symbols);
            }
            ProofFact::Membership(membership) => {
                let value = membership.value;
                membership.domain_symbol = remapped(membership.domain_symbol, symbols);
                membership_domain_arguments = membership.domain_arguments;
                self.expression_table.remap_symbols_in(value, symbols);
            }
            ProofFact::Proposition(application) => {
                let arguments = application.arguments;
                application.proposition = remapped(application.proposition, symbols);
                for argument in &mut application.binder_arguments {
                    argument.symbol = remapped(argument.symbol, symbols.authored());
                }
                for offset in 0..arguments.len() {
                    let expression = self.expression_table.expression_handles(arguments)[offset];
                    self.expression_table.remap_symbols_in(expression, symbols);
                }
            }
        }
        for offset in 0..membership_domain_arguments.len() {
            let argument = self
                .type_reference_table
                .type_reference_handles(membership_domain_arguments)[offset];
            self.remap_type_reference_symbols_in(argument, symbols);
        }
    }
}
