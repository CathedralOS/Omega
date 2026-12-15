/*
    Statements, including the operand-hoisting rewrites.

    Most statements lower one-to-one. Runtime-indexed operand reads and
    unconditional value calls are hoisted into synthetic `let` bindings ahead
    of the rewritten statement, so later passes see only root-level reads and
    plain locals. A guarded arm's calls are never moved: they keep their
    authored evaluation point inside the arm, and the checking stage evaluates
    them there in operand order.

    Resolved bodies therefore contain the saved evaluations in execution order.
    Typing reads each generated local's initializer when its type is inferred.

    This module owns the statement entry point. `statement_nodes` lowers
    each statement node, transition guard and target, `indexed_read_hoisting`
    hoists runtime-indexed operand reads (and pure builtin guard calls),
    `value_call_hoisting` hoists unconditional scalar value calls and
    `match_subject_hoisting` hoists membership and comparison match
    subjects. `place_operand_capture` captures evaluated address operands
    for unconditional reads, writes and loans without extracting their pointee.
    All these owners mint their temps through `hoist_temps`.
*/

mod assembly;
pub(in crate::lowering) mod hoist_temps;
mod indexed_read_hoisting;
mod match_subject_hoisting;
mod place_operand_capture;
mod statement_nodes {
    /* One-to-one lowering of statement nodes, transition guards and targets. */

    use super::assembly::lower;
    use crate::declaration_selection::BuildOperation;
    use crate::lowering::expression::expression_table;
    use crate::lowering::expression::lower_private_expression_into_table;
    use crate::lowering::expression::lower_static_machine_argument;
    use crate::lowering::lowerer::Lowerer;
    use crate::lowering::name::lower_name;
    use crate::lowering::name::lower_names;
    use crate::lowering::statement::hoist_temps::hoist_into_temp;
    use crate::lowering::statement::indexed_read_hoisting::{
        OperandHoisting, hoist_child, hoist_operand_indexed_reads,
    };
    use crate::lowering::statement::match_subject_hoisting::{
        guard_hoists_operands, hoist_comparison_match_subject, hoist_membership_match_subject,
        is_reference_struct_parameter_member,
    };
    use crate::lowering::statement::place_operand_capture::{
        SelectorCapture, capture_address_operands, capture_reference_initializer_selectors,
        capture_subject_address_operands,
    };
    use crate::lowering::statement::value_call_hoisting::hoist_scalar_value_call_comparison;
    use crate::source_resolved::expression::ExpressionHandle;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::signature::CrashCause;
    use crate::source_resolved::statement::{
        AssemblyFact, AssemblyFactKind, Assignment, Call, CallStorage, EvidenceForwarding,
        LocalData, LocalDataStorage, NamedTransitionTarget, NamedTransitionTargetStorage,
        OutcomeProofSelector, ProofOutputBindingStatement, ProofOutputSelector, RootBinding,
        Statement, Transition, TransitionExit, TransitionGuard, TransitionTarget,
    };
    use crate::source_resolved::types::TypeReference;
    use crate::tables::syntax_expressions;
    use arena::HandleSpan;
    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;
    use syntax::identifier::Identifier;
    use syntax::statement::StatementNode;
    use syntax::statement::TransitionGuardNode;
    use syntax::statement::TransitionTargetHandle;
    use syntax::statement::TransitionTargetNode;
    use syntax_trees::{self as syntax, SyntaxTrees};

    fn has_build_record_owner(lowerer: &Lowerer, at: source_text::SourceSpan) -> bool {
        use crate::source_resolved::data::TypeParameterKind;
        use symbols::SymbolKind;

        let program = &lowerer.symbol_resolved_trees;
        if let Some(scope) = &lowerer.machine_body
            && scope.ordinal < program.machines.len()
        {
            let machine = &program.machines[scope.ordinal];
            if machine
                .conformance_bounds
                .iter()
                .any(|bound| bound.binder_name.as_str() == "Build")
            {
                return true;
            }
            if let Some(binder) = program
                .machine_type_parameters(machine)
                .iter()
                .find(|p| p.name.as_str() == "Build")
            {
                match &binder.kind {
                    TypeParameterKind::Implementation => return true,
                    TypeParameterKind::Const { type_reference }
                        if is_record_schema(program, type_reference) =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
        !program
            .symbols
            .top_level_candidates_from_source(
                "Build",
                &[SymbolKind::Conformance, SymbolKind::Trait],
                at,
            )
            .is_empty()
    }

    fn is_record_schema<'a>(
        program: &'a crate::source_resolved::SymbolResolvedTrees,
        mut reference: &'a TypeReference,
    ) -> bool {
        let symbol = loop {
            match reference {
                TypeReference::AliasUse { expansion, .. } => reference = expansion,
                TypeReference::Constrained(constraint) => {
                    reference = program.child_type_reference(constraint.base_type)
                }
                TypeReference::Named { symbol, .. } => break *symbol,
                TypeReference::Generic(application) => break application.base_symbol,
                _ => return false,
            }
        };
        symbol.is_valid() && program.symbols.get(symbol).kind == symbols::SymbolKind::Trait
    }

    fn lower_root_binding(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        binding: &syntax::statement::RootBinding,
    ) -> Result<Vec<Statement>, Diagnostic> {
        Ok(vec![Statement::RootBinding(RootBinding {
            receiver: lower_statement_expression(lowerer, syntax_trees, binding.receiver)?,
            slot: lower_names(syntax_trees, &binding.slot).into_boxed_slice(),
            implementation: lower_names(syntax_trees, &binding.implementation).into_boxed_slice(),
            implementation_operand: if binding.implementation_operand.is_valid() {
                if !matches!(
                    syntax_expressions(syntax_trees).expression(binding.implementation_operand),
                    syntax::expression::ExpressionNode::Name { .. }
                ) {
                    lower_statement_expression(
                        lowerer,
                        syntax_trees,
                        binding.implementation_operand,
                    )?
                } else {
                    let exposure = lowerer.current_authored_expression_exposure.take();
                    let lowered = crate::lowering::expression::lower_expression_into_table(
                        lowerer,
                        syntax_trees,
                        binding.implementation_operand,
                    );
                    lowerer.current_authored_expression_exposure = exposure;
                    lowered?
                }
            } else {
                crate::source_resolved::expression::ExpressionHandle::invalid()
            },
            source_span: binding.source_span,
        })])
    }

    pub(crate) fn lower_statement_node(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        statement: &StatementNode,
        statement_index: usize,
        has_preceding_transition: bool,
    ) -> Result<Vec<Statement>, Diagnostic> {
        match statement {
            StatementNode::AuthoredAssembly(handle) => Err(Diagnostic::error(
                "source assembly reached statement lowering before preparation",
            )
            .with_source_span(
                syntax_trees
                    .statements
                    .authored_assembly(*handle)
                    .source_span,
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)),
            StatementNode::Assembly(handle) => {
                lower(lowerer, syntax_trees, *handle, statement_index)
                    .map(|handle| vec![Statement::Assembly(handle)])
            }
            StatementNode::RootBinding(binding) => {
                lower_root_binding(lowerer, syntax_trees, binding)
            }
            StatementNode::AssemblyFact(fact) => Ok(vec![Statement::AssemblyFact(AssemblyFact {
                kind: match fact.kind {
                    syntax::statement::AssemblyFactKind::Requires => AssemblyFactKind::Requires,
                    syntax::statement::AssemblyFactKind::Ensures => AssemblyFactKind::Ensures,
                },
                expression: lower_statement_expression(lowerer, syntax_trees, fact.expression)?,
            })]),
            StatementNode::Assignment(assignment) => {
                if let Some(machine) = &lowerer.machine_body
                    && let Some((target, source)) = evidence_forwarding_names(
                        &machine.evidence_names,
                        syntax_trees,
                        assignment.target,
                        assignment.value,
                    )
                {
                    lowerer
                        .symbol_resolved_trees
                        .evidence_forwardings
                        .push(EvidenceForwarding {
                            machine_root_index: machine.ordinal,
                            machine_name: DiagnosticName::generated(&machine.name),
                            state_name: DiagnosticName::generated(
                                lowerer.current_state_name.as_deref().unwrap_or_default(),
                            ),
                            machine_symbol: SymbolHandle::invalid(),
                            state_symbol: SymbolHandle::invalid(),
                            statement_index,
                            target: lower_name(syntax_trees, target),
                            source: lower_name(syntax_trees, source),
                            source_conformance: None,
                        });
                    return Ok(Vec::new());
                }
                let target = lower_statement_expression(lowerer, syntax_trees, assignment.target)?;
                let value = lower_statement_expression(lowerer, syntax_trees, assignment.value)?;
                let mut hoisted = Vec::new();
                let target = capture_address_operands(lowerer, target, &mut hoisted);
                let value = hoist_operand_indexed_reads(
                    lowerer,
                    value,
                    &mut hoisted,
                    OperandHoisting::Computation,
                );
                let value = if is_reference_struct_parameter_member(lowerer, value) {
                    hoist_child(lowerer, value, &mut hoisted, OperandHoisting::Value)
                } else {
                    value
                };
                hoisted.push(Statement::Assignment(Assignment { target, value }));
                Ok(hoisted)
            }
            StatementNode::Call(statement) => {
                let call = statement.call(syntax_trees);
                if !statement.discards_result
                    && syntax::root_bindings::is_root_binding_candidate(syntax_trees, call)
                    && !has_build_record_owner(lowerer, call.target.source_span())
                {
                    let binding =
                        syntax::root_bindings::root_binding_declaration(syntax_trees, call)
                            .map_err(|diagnostic| {
                                diagnostic.with_refusal_kind(
                                    diagnostics::ResolutionRefusalKind::InvalidRootBinding,
                                )
                            })?;
                    return lower_root_binding(lowerer, syntax_trees, &binding);
                }
                let build_declaration = BuildOperation::from_call_target(
                    call.target.as_str(syntax_trees),
                )
                .is_some_and(|operation| {
                    operation.selects_product_declarations()
                        && !matches!(
                            operation,
                            BuildOperation::NativeBinding | BuildOperation::NativeExport
                        )
                });
                let receiver_path = syntax_trees.expression_identifier_path(call.receiver);
                // A static qualifier may carry type arguments. A runtime projection
                // keeps its place (including indexes) in the complete callee below.
                if build_declaration || (call.target_is_static && receiver_path.is_none()) {
                    let expression =
                        lower_statement_expression(lowerer, syntax_trees, statement.expression)?;
                    return Ok(vec![Statement::Evaluate {
                        expression,
                        discards_result: statement.discards_result,
                    }]);
                }
                let callee = call
                    .callee
                    .is_valid()
                    .then(|| {
                        lower_private_expression_into_table(lowerer, syntax_trees, call.callee)
                    })
                    .transpose()?
                    .unwrap_or_else(ExpressionHandle::invalid);
                let receiver = match receiver_path {
                    Some((base, suffix_rev)) => {
                        lower_statement_path_members(lowerer, syntax_trees, base, suffix_rev)
                    }
                    None => HandleSpan::empty(),
                };
                let arguments = lower_statement_expressions(
                    lowerer,
                    syntax_trees,
                    syntax_trees.expressions.expression_handles(call.arguments),
                )?;
                let mut hoisted = Vec::new();
                if !lowerer.reference_struct_parameters.is_empty() {
                    for offset in 0..arguments.count() {
                        let argument = expression_table(lowerer).expression_handles(arguments)
                            [offset as usize];
                        if is_reference_struct_parameter_member(lowerer, argument) {
                            let temp = hoist_into_temp(lowerer, argument, &mut hoisted);
                            expression_table(lowerer)
                                .set_expression_handle_at_offset(arguments, offset, temp);
                        }
                    }
                }
                let machine_arguments = if call.machine_arguments.is_empty() {
                    Box::default()
                } else {
                    let mut lowered_args = Vec::with_capacity(call.machine_arguments.len());
                    for argument in &call.machine_arguments {
                        lowered_args.push(lower_static_machine_argument(
                            lowerer,
                            syntax_trees,
                            argument,
                        )?);
                    }
                    lowered_args.into_boxed_slice()
                };
                let lowered_call = Call {
                    receiver_symbol: SymbolHandle::invalid(),
                    target_symbol: SymbolHandle::invalid(),
                    target: lower_name(syntax_trees, &call.target),
                    storage: CallStorage {
                        callee,
                        target_is_static: call.target_is_static,
                        unresolved_name: Default::default(),
                        receiver_root_symbol: SymbolHandle::invalid(),
                        receiver,
                        lifetime_arguments: lower_names(syntax_trees, &call.lifetime_arguments)
                            .into_boxed_slice(),
                        machine_arguments,
                        arguments,
                        evidence_arguments: lower_names(
                            syntax_trees,
                            syntax_trees
                                .expressions
                                .evidence_arguments(call.evidence_arguments),
                        )
                        .into_boxed_slice(),
                        operational_acknowledgement: call.operational_acknowledgement,
                        discards_result: statement.discards_result,
                        authored_call_selection: None,
                        authored_static_argument_selections: Box::default(),
                    },
                };
                hoisted.push(Statement::Call(lowered_call));
                Ok(hoisted)
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let call = lower_statement_expression(lowerer, syntax_trees, binding.call)?;
                let mut runtime_value = None;
                let outputs = syntax_trees
                    .statements
                    .proof_output_selectors(binding.bindings);
                let mut selectors = Vec::with_capacity(outputs.len());
                for entry in outputs {
                    let output_field_str = entry.output_field.as_str(syntax_trees);
                    let binding_str = entry.binding.as_str(syntax_trees);
                    if binding_str != "_" {
                        if output_field_str == "value" {
                            if runtime_value.is_none() {
                                runtime_value = Some(entry);
                            }
                        } else if let Some(machine) = &mut lowerer.machine_body {
                            machine.evidence_names.push(binding_str.to_owned());
                        }
                    }
                    selectors.push(ProofOutputSelector {
                        output_field: lower_name(syntax_trees, &entry.output_field),
                        binding: lower_name(syntax_trees, &entry.binding),
                    });
                }
                let bindings = selectors.into_boxed_slice();
                let mut lowered = Vec::with_capacity(usize::from(runtime_value.is_some()) + 1);
                if let Some(runtime_value) = runtime_value {
                    lowered.push(Statement::LocalData(LocalData {
                        symbol: SymbolHandle::invalid(),
                        name: lower_name(syntax_trees, &runtime_value.binding),
                        storage: LocalDataStorage {
                            role: language_core::LocalBindingRole::Value,
                            type_reference: TypeReference::Unit,
                            initial_value: call,
                            is_mutable: false,
                            type_is_inferred: true,
                            is_operand_capture: false,
                            relevance: language_core::BindingRelevance::Relevant,
                            pattern_fields: Default::default(),
                        },
                    }));
                }
                lowered.push(Statement::ProofOutputBindingStatement(
                    ProofOutputBindingStatement {
                        machine_symbol: SymbolHandle::invalid(),
                        state_symbol: SymbolHandle::invalid(),
                        statement_index,
                        bindings,
                        call,
                    },
                ));
                Ok(lowered)
            }
            StatementNode::Expression(expression) => {
                let mut hoisted = Vec::new();
                let expression = lower_statement_expression(lowerer, syntax_trees, *expression)?;
                let expression = hoist_operand_indexed_reads(
                    lowerer,
                    expression,
                    &mut hoisted,
                    OperandHoisting::Computation,
                );
                hoisted.push(Statement::Expression(expression));
                Ok(hoisted)
            }
            StatementNode::LocalData(local_data) => {
                let mut declaration = crate::lowering::state::lower_local_declaration(
                    lowerer,
                    syntax_trees,
                    local_data,
                )?;
                let initial_value = if local_data.initial_value.is_valid() {
                    lower_statement_expression(lowerer, syntax_trees, local_data.initial_value)?
                } else {
                    ExpressionHandle::invalid()
                };
                let mut hoisted = Vec::new();
                let initial_value = if declaration.role
                    == language_core::LocalBindingRole::DispatchSubject
                    && initial_value.is_valid()
                {
                    capture_subject_address_operands(lowerer, initial_value, &mut hoisted)
                } else {
                    initial_value
                };
                let initial_value = if initial_value.is_valid() {
                    hoist_operand_indexed_reads(
                        lowerer,
                        initial_value,
                        &mut hoisted,
                        OperandHoisting::Computation,
                    )
                } else {
                    initial_value
                };
                declaration.initial_value = initial_value;
                if initial_value.is_valid() {
                    capture_reference_initializer_selectors(
                        lowerer,
                        initial_value,
                        SelectorCapture::BeforeWrites,
                        &mut hoisted,
                    );
                }
                hoisted.push(Statement::LocalData(declaration));
                Ok(hoisted)
            }
            StatementNode::Dispatch(handle) => Err(Diagnostic::error(
                "source dispatch reached statement lowering before preparation",
            )
            .with_source_span(syntax_trees.statements.dispatch(*handle).source_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)),
            StatementNode::Transition(transition) => {
                let mut hoisted = Vec::new();
                let outer_captures = lowerer.expression_match_captures.len();
                let source_patterns = syntax_trees
                    .statements
                    .transition_patterns(transition.patterns);
                let mut patterns = Vec::with_capacity(source_patterns.len());
                for source in source_patterns {
                    let subject =
                        lower_statement_expression(lowerer, syntax_trees, source.subject)?;
                    let capture = expression_table(lowerer).insert_transition_subject(subject);
                    let pattern =
                        crate::lowering::expression::match_dispatch::lower_destructure_pattern(
                            lowerer,
                            syntax_trees,
                            source.pattern,
                            source.capture,
                            capture,
                        )?;
                    let crate::source_resolved::expression::MatchPattern::Destructure(pattern) =
                        pattern
                    else {
                        unreachable!()
                    };
                    lowerer.expression_match_captures.push(
                        crate::lowering::lowerer::MatchArmCapture {
                            syntax_capture: source.capture,
                            syntax_head: source.pattern.head,
                            resolved_capture: capture,
                            resolved_head: pattern.head,
                        },
                    );
                    patterns.push(crate::source_resolved::statement::TransitionPattern {
                        is_structural: source.is_structural,
                        subject,
                        capture,
                        pattern,
                    });
                }

                let guard = lower_transition_guard_node(lowerer, syntax_trees, transition.guard)?;
                if let TransitionGuard::When(expression) = guard {
                    hoist_membership_match_subject(
                        lowerer,
                        syntax_trees,
                        transition.guard,
                        expression,
                        &mut hoisted,
                    );
                }
                let unconditional = !has_preceding_transition
                    && transition.patterns.is_empty()
                    && matches!(transition.guard, TransitionGuardNode::Always);
                let target = lower_transition_target_node(
                    lowerer,
                    syntax_trees,
                    transition.target,
                    &mut hoisted,
                    unconditional,
                )?;
                let continuation = if transition.continuation.is_valid() {
                    Some(lower_transition_target_node(
                        lowerer,
                        syntax_trees,
                        transition.continuation,
                        &mut hoisted,
                        unconditional,
                    )?)
                } else {
                    None
                };
                if let TransitionGuard::When(expression) = guard {
                    if !has_preceding_transition {
                        hoist_scalar_value_call_comparison(
                            lowerer,
                            syntax_trees,
                            transition.guard,
                            expression,
                            &mut hoisted,
                        );
                    }
                    if guard_hoists_operands(lowerer, expression)
                        && !hoist_comparison_match_subject(
                            lowerer,
                            syntax_trees,
                            transition.guard,
                            expression,
                            &mut hoisted,
                        )
                        && !has_preceding_transition
                    {
                        hoist_operand_indexed_reads(
                            lowerer,
                            expression,
                            &mut hoisted,
                            OperandHoisting::Guard,
                        );
                    }
                }
                lowerer.expression_match_captures.truncate(outer_captures);
                let proof_selectors = if transition.proof_selectors.is_empty() {
                    Box::default()
                } else {
                    syntax_trees
                        .statements
                        .outcome_proof_selectors(transition.proof_selectors)
                        .iter()
                        .map(|selector| OutcomeProofSelector {
                            output_field: lower_name(syntax_trees, &selector.output_field),
                            binding: lower_name(syntax_trees, &selector.binding),
                        })
                        .collect::<Vec<_>>()
                        .into_boxed_slice()
                };
                hoisted.push(Statement::Transition(Transition {
                    source_guard: None,
                    patterns: patterns.into_boxed_slice(),
                    target,
                    continuation,
                    guard,
                    proof_selectors,
                    exit: match transition.exit {
                        syntax::statement::TransitionExit::Ordinary => TransitionExit::Ordinary,
                        syntax::statement::TransitionExit::Crash(cause) => {
                            TransitionExit::Crash(match cause {
                                syntax::item::CrashCause::Trap => CrashCause::Trap,
                                syntax::item::CrashCause::Abort => CrashCause::Abort,
                            })
                        }
                    },
                    subject_count: transition.subject_count,
                    ends_dispatch: transition.ends_dispatch,
                    source_span: transition.source_span,
                }));
                Ok(hoisted)
            }
        }
    }

    fn evidence_forwarding_names<'syntax>(
        evidence_names: &[String],
        syntax_trees: &'syntax SyntaxTrees,
        target: syntax::expression::ExpressionHandle,
        source: syntax::expression::ExpressionHandle,
    ) -> Option<(&'syntax Identifier, &'syntax Identifier)> {
        if evidence_names.is_empty() {
            return None;
        }
        let target = bare_syntax_name(syntax_trees, target)?;
        let source = bare_syntax_name(syntax_trees, source)?;
        let target_str = target.as_str(syntax_trees);
        let source_str = source.as_str(syntax_trees);
        evidence_names
            .iter()
            .any(|name| name == target_str || name == source_str)
            .then_some((target, source))
    }

    fn bare_syntax_name(
        syntax_trees: &SyntaxTrees,
        expression: syntax::expression::ExpressionHandle,
    ) -> Option<&Identifier> {
        let syntax::expression::ExpressionNode::Name {
            members: path,
            application: path_application,
        } = syntax_trees.expressions.expression(expression)
        else {
            return None;
        };
        if path_application.is_some() {
            return None;
        }
        let [name] = syntax_trees
            .expressions
            .identifier_path_members(path.to_owned())
        else {
            return None;
        };
        Some(name)
    }

    pub(in crate::lowering) fn lower_statement_expression(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        expression: syntax::expression::ExpressionHandle,
    ) -> Result<crate::source_resolved::expression::ExpressionHandle, Diagnostic> {
        lower_private_expression_into_table(lowerer, syntax_trees, expression)
    }

    fn lower_statement_expressions(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        expressions: &[syntax::expression::ExpressionHandle],
    ) -> Result<HandleSpan<crate::source_resolved::expression::ExpressionHandle>, Diagnostic> {
        if expressions.is_empty() {
            return Ok(HandleSpan::empty());
        }
        let span = expression_table(lowerer).reserve_expression_handles(
            expressions
                .len()
                .try_into()
                .expect("expression span overflow"),
        );

        for (offset, expression) in expressions.iter().enumerate() {
            let expression =
                lower_private_expression_into_table(lowerer, syntax_trees, *expression)?;
            expression_table(lowerer).set_expression_handle_at_offset(
                span,
                offset
                    .try_into()
                    .expect("expression handle span count overflow"),
                expression,
            );
        }

        Ok(span)
    }

    fn lower_transition_guard_node(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        guard: TransitionGuardNode,
    ) -> Result<TransitionGuard, Diagnostic> {
        match guard {
            TransitionGuardNode::Always => Ok(TransitionGuard::Always),
            TransitionGuardNode::When(expression) => Ok(TransitionGuard::When(
                lower_statement_expression(lowerer, syntax_trees, expression)?,
            )),
        }
    }

    fn lower_transition_target_node(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        target: TransitionTargetHandle,
        hoisted: &mut Vec<Statement>,
        unconditional: bool,
    ) -> Result<TransitionTarget, Diagnostic> {
        match syntax_trees.statements.transition_target(target) {
            TransitionTargetNode::Named(expression) => {
                let call = syntax_trees.expressions.call(*expression);
                let callee = lower_statement_expression(lowerer, syntax_trees, call.callee)?;
                let arguments = lower_statement_expressions(
                    lowerer,
                    syntax_trees,
                    syntax_trees.expressions.expression_handles(call.arguments),
                )?;
                // Stage 01 classifies only bare unqualified calls as named
                // transition targets (`classify_transition_target_handle`).
                debug_assert!(
                    syntax_trees.has_empty_receiver_path(call.receiver),
                    "a named transition target carries no receiver path"
                );
                for offset in 0..if unconditional { arguments.count() } else { 0 } {
                    let argument =
                        expression_table(lowerer).expression_handles(arguments)[offset as usize];
                    let rewritten = hoist_operand_indexed_reads(
                        lowerer,
                        argument,
                        hoisted,
                        OperandHoisting::Computation,
                    );
                    if rewritten != argument {
                        expression_table(lowerer)
                            .set_expression_handle_at_offset(arguments, offset, rewritten);
                    }
                }
                Ok(TransitionTarget::Named(NamedTransitionTarget {
                    receiver_symbol: Default::default(),
                    head_symbol: SymbolHandle::invalid(),
                    symbol: SymbolHandle::invalid(),
                    storage: NamedTransitionTargetStorage {
                        callee,
                        unresolved_name: Default::default(),
                        operational_acknowledgement: call.operational_acknowledgement,
                        path: lower_statement_path_members(
                            lowerer,
                            syntax_trees,
                            std::slice::from_ref(&call.target),
                            std::iter::empty(),
                        ),
                        arguments,
                        evidence_arguments: lower_names(
                            syntax_trees,
                            syntax_trees
                                .expressions
                                .evidence_arguments(call.evidence_arguments),
                        )
                        .into_boxed_slice(),
                        source_span: call.target.source_span(),
                        authored_call_selection: None,
                    },
                }))
            }
            TransitionTargetNode::Value(expression) => {
                let expression = lower_statement_expression(lowerer, syntax_trees, *expression)?;
                let expression = if unconditional {
                    hoist_operand_indexed_reads(
                        lowerer,
                        expression,
                        hoisted,
                        OperandHoisting::Computation,
                    )
                } else {
                    expression
                };
                Ok(TransitionTarget::Value(expression))
            }
            TransitionTargetNode::Terminal => Ok(TransitionTarget::Terminal),
        }
    }

    fn lower_statement_path_members<'syntax>(
        lowerer: &mut Lowerer,
        syntax_trees: &SyntaxTrees,
        base: &'syntax [Identifier],
        suffix_rev: impl ExactSizeIterator<Item = &'syntax Identifier>,
    ) -> HandleSpan<DiagnosticName> {
        if base.is_empty() && suffix_rev.len() == 0 {
            return HandleSpan::empty();
        }
        let members = &mut lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .statement_path_members;
        let path = base.iter().chain(suffix_rev);
        let span = members.insert_many(path.map(|name| lower_name(syntax_trees, name)));
        if span.len() - base.len() > 1 {
            members.span_mut_or_empty(span)[base.len()..].reverse();
        }
        span
    }
}
mod value_call_hoisting;

use crate::lowering::lowerer::Lowerer;
use crate::lowering::statement::statement_nodes::lower_statement_node;
use crate::source_resolved::statement::Statement;
use diagnostics::Diagnostic;
use syntax_trees::{self as syntax, SyntaxTrees};

/*
    Lowers a syntax statement to one or more symbol-resolved statements.

    Most statements lower one-to-one. Assignments and local-data declarations
    can yield EXTRA statements first: every runtime-indexed read `arr[i]` used
    as a SUB-EXPRESSION OPERAND (a child of a binary/cast/etc., not the root of
    the value) is hoisted into a synthetic `let __hoist_N = arr[i];` placed
    before the rewritten statement, and the operand is replaced with a name
    referencing that temp. The hoisted `let` is itself a root-level whole-value
    indexed read, which already lowers natively; the rewritten parent then only
    reads a plain local. The hoisted statements come first so later passes seed
    and resolve the temps' symbols (locals are bound by ORDER + NAME).
*/
/*
    A block value lowers each statement with the ordinary statement lowering,
    so a statement's hoisted evaluations stay inside the block, before it, and
    run only when the arm is selected. The final value is hoisted as a body's
    final value is. The statements join the declaration statement arena as one
    span, like an assembly block's instructions; the enclosing body's own span
    is appended after its statements are lowered, so the two stay separate.
*/
pub(crate) fn lower_block_value(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    block: syntax::expression::TableBlockExpression,
) -> Result<crate::source_resolved::expression::ExpressionHandle, Diagnostic> {
    use crate::lowering::expression::expression_table;
    use crate::lowering::statement::indexed_read_hoisting::{
        OperandHoisting, hoist_operand_indexed_reads,
    };
    use crate::source_resolved::expression::{
        ExpressionHandle, ExpressionNode, TableBlockExpression,
    };
    let source_statements = syntax_trees.statements.block_statements(block.statements);
    let mut statements = Vec::with_capacity(source_statements.len());
    for statement in source_statements {
        let lowered =
            lower_statement_handle(lowerer, syntax_trees, *statement, statements.len(), false)?;
        if let [Statement::RootBinding(binding)] = lowered.as_slice() {
            // A block value accepts ordinary calls. Selecting the toolchain operation
            // here must keep the same block restriction as a dedicated root binding.
            let span = match syntax_trees.statements.statement(*statement) {
                syntax::statement::StatementNode::Call(call) => syntax_trees
                    .expression_identifier_path(call.call(syntax_trees).receiver)
                    .and_then(|(base, suffix_rev)| base.first().or_else(|| suffix_rev.last()))
                    .map(|owner| owner.source_span())
                    .unwrap_or(binding.source_span),
                _ => binding.source_span,
            };
            return Err(
                Diagnostic::error(syntax::root_bindings::BLOCK_VALUE_STATEMENT_ERROR)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidRootBinding)
                    .with_source_span(span),
            );
        }
        statements.extend(lowered);
    }
    let tail = if block.tail.is_valid() {
        let tail = crate::lowering::expression::lower_private_expression_into_table(
            lowerer,
            syntax_trees,
            block.tail,
        )?;
        hoist_operand_indexed_reads(lowerer, tail, &mut statements, OperandHoisting::Computation)
    } else {
        ExpressionHandle::invalid()
    };
    let statements = if statements.is_empty() {
        arena::HandleSpan::empty()
    } else {
        lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .state_statements
            .insert_many(statements)
    };
    Ok(
        expression_table(lowerer).insert(ExpressionNode::Block(TableBlockExpression {
            statements,
            statement_nodes: arena::HandleSpan::empty(),
            tail,
        })),
    )
}

pub(crate) fn lower_statement_handle(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    statement: syntax::statement::StatementHandle,
    statement_index: usize,
    has_preceding_transition: bool,
) -> Result<Vec<Statement>, Diagnostic> {
    lower_statement_node(
        lowerer,
        syntax_trees,
        syntax_trees.statements.statement(statement),
        statement_index,
        has_preceding_transition,
    )
}
