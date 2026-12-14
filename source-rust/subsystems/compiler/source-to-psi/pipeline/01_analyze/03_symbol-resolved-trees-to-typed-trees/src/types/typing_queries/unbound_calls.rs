use super::*;

/// The declarations a call may name directly.
pub(super) struct DeclaredCallTargets<'program> {
    program: &'program TypedTrees,
    // Keys of the program's mathematical definitions, sorted.
    mathematical_definitions: Vec<(u32, u32)>,
}

impl<'program> DeclaredCallTargets<'program> {
    pub(super) fn new(program: &'program TypedTrees) -> Self {
        let mut mathematical_definitions = program
            .mathematical_definitions()
            .iter()
            .map(|definition| crate::lowerer::symbol_key(definition.symbol))
            .collect::<Vec<_>>();
        if mathematical_definitions.len() > 1 && !mathematical_definitions.is_sorted() {
            mathematical_definitions.sort_unstable();
        }
        Self {
            program,
            mathematical_definitions,
        }
    }

    /// Whether `symbol` is a declaration this call form names. Typing only
    /// says the call is bound; what the call must establish is judged where
    /// the declaration holding it is read.
    pub(super) fn declares(&self, symbol: SymbolHandle, receiver: Option<SymbolHandle>) -> bool {
        let program = self.program;
        // A requirement has a declaration before it has a supplied body. Retain
        // its exact signature for lowering; availability and call obligations do
        // not become facts merely because preparation can identify the target.
        if !symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(symbol) {
            return false;
        }
        if let Some(receiver) = receiver
            && receiver.is_valid()
            && program.symbols.symbols().nodes().is_valid(receiver)
            && matches!(
                program.static_record_bound_requirement(
                    program.symbols.get(receiver).parent,
                    receiver,
                    symbol,
                ),
                Ok(Some(_))
            )
        {
            return true;
        }
        match program.symbols.get(symbol).kind {
            // Named mathematical definitions use their retained source row.
            // Sealed Identity has its own mathematical statement call form.
            // A module may qualify either; a value never does.
            SymbolKind::MathematicalDefinition => {
                return receiver.is_none_or(|receiver| static_namespace(program, receiver))
                    && match program.symbols.fixed_core_declaration_for_symbol(symbol) {
                        // Identity has a mathematical call form among the fixed
                        // declarations. Binding it judges neither its operands
                        // nor the statement it forms.
                        Some(symbols::FixedCoreDeclaration::Identity) => true,
                        Some(_) => false,
                        None => {
                            !self.mathematical_definitions.is_empty()
                                && self
                                    .mathematical_definitions
                                    .binary_search(&crate::lowerer::symbol_key(symbol))
                                    .is_ok()
                        }
                    };
            }
            SymbolKind::Proposition => {
                return receiver.is_none_or(|receiver| static_namespace(program, receiver))
                    && program.proposition_definition_by_symbol(symbol).is_some();
            }
            // A compiler operation such as `embed(value)` has one bare name
            // and no qualified or receiver form.
            SymbolKind::BuiltinFunction => {
                return receiver.is_none()
                    && program
                        .symbols
                        .builtin_function_for_symbol(symbol)
                        .is_some();
            }
            // generics.md, "Callable parameter types": a static callable
            // parameter is called through its complete written callable
            // contract. One whose type is still to be inferred has no
            // contract to call through and stays a request.
            SymbolKind::MachineParameter => {
                return receiver.is_none()
                    && program.retained_static_machine_contract(symbol).is_some();
            }
            // A logical application keeps its proof binder and full contract;
            // identifying it grants no executable target or proven conclusion.
            SymbolKind::TypeParameter => {
                return receiver.is_none() && program.proof_parameter_contract(symbol).is_some();
            }
            // A relation parameter such as `R: C -> C -> Type` is applied
            // through its written arity (`IsMere(R(a, b))`). Naming it proves
            // nothing; the reader of the holding declaration binds it.
            SymbolKind::PropositionParameter => {
                return receiver.is_none()
                    && program
                        .first_data_type_parameter_by_symbol(symbol)
                        .is_some_and(|parameter| {
                            matches!(
                                parameter.kind,
                                crate::source_state::data::TypeParameterKind::Proposition { .. }
                            )
                        });
            }
            SymbolKind::Machine | SymbolKind::State => {
                if program.machine_by_own_or_state_symbol(symbol).is_some()
                    || program.operator_definition_by_symbol(symbol).is_some()
                    || program.trait_machine_signature(symbol).is_some()
                {
                    return receiver.is_none_or(|receiver| static_namespace(program, receiver));
                }
            }
            _ => {
                if program.operator_definition_by_symbol(symbol).is_some()
                    || program.trait_machine_signature(symbol).is_some()
                {
                    return receiver.is_none_or(|receiver| static_namespace(program, receiver));
                }
            }
        }
        // An evidence child belongs to its actual bound namespace. Reuse the
        // applied-requirement query; a similarly named binder or a value receiver
        // cannot supply this declaration, and ambiguity remains unavailable.
        let binder = program.symbols.get(symbol).parent;
        binder.is_valid()
            && program.symbols.symbols().nodes().is_valid(binder)
            && program.symbols.get(binder).kind == SymbolKind::ConformanceParameter
            && receiver.is_none_or(|receiver| receiver == binder)
            && matches!(
                program.evidence_bound_requirement(
                    program.symbols.get(binder).parent,
                    binder,
                    symbol,
                ),
                Ok(Some(_))
            )
    }

    /// The same checked row identifies an inline body or an existing machine.
    /// Closing its original selection records that choice, not its validity.
    pub(super) fn named_call(&self, target: SymbolHandle, receiver: CallReceiver) -> bool {
        let CallReceiver::Named(namespace) = receiver else {
            return false;
        };
        matches!(
            self.program.named_conformance_member(namespace, target),
            Ok(Some(_))
        ) || (namespace.is_valid()
            && self.program.symbols.symbols().nodes().is_valid(namespace)
            && matches!(
                self.program.static_record_bound_requirement(
                    self.program.symbols.get(namespace).parent,
                    namespace,
                    target,
                ),
                Ok(Some(_))
            ))
    }

    pub(super) fn named_expression_call(
        &self,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> bool {
        matches!(
            self.program.named_conformance_call_member(call),
            Ok(Some(_))
        ) || self
            .program
            .expression_table
            .name_path_node(call.receiver)
            .is_some_and(|receiver| {
                receiver.symbol.is_valid()
                    && self
                        .program
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(receiver.symbol)
                    && matches!(
                        self.program.static_record_bound_requirement(
                            self.program.symbols.get(receiver.symbol).parent,
                            receiver.symbol,
                            call.target_symbol,
                        ),
                        Ok(Some(_))
                    )
            })
    }

    /// What a call typing did not bind still asks of a later pass, or `None`
    /// for a call of a declared target.
    pub(super) fn unserved(
        &self,
        target: SymbolHandle,
        receiver: CallReceiver,
    ) -> Option<DeferredRequest> {
        let receiver = match receiver {
            CallReceiver::Absent => None,
            CallReceiver::Named(symbol) => Some(symbol),
            CallReceiver::Value => return Some(DeferredRequest::ReceiverCallSelection),
        };
        if self.declares(target, receiver) {
            return None;
        }
        Some(
            if receiver.is_some_and(|receiver| !static_namespace(self.program, receiver)) {
                DeferredRequest::ReceiverCallSelection
            } else if !target.is_valid() {
                DeferredRequest::UnresolvedCallTarget
            } else {
                DeferredRequest::UncallableCallTarget
            },
        )
    }
}

/// Closes exact named operation choices before recording calls typing left
/// without a declared target on their owning declaration. Selection closure
/// identifies a public requirement; it grants no body or contract judgment.
///
/// Keep a missing import's qualified name where ordinary lookup has already
/// ruled out a declaration. A receiver that denotes a value supplies no import.
pub(super) fn unbound_call_path(
    result: crate::source_symbols::UnresolvedName,
    receiver_bound: bool,
    members: &[crate::source_state::name::Identifier],
    target: Option<&crate::source_state::name::Identifier>,
) -> Option<Box<str>> {
    if receiver_bound || result != crate::source_symbols::UnresolvedName::NoVisibleDeclaration {
        return None;
    }
    let mut names = members
        .iter()
        .chain(target)
        .flat_map(|name| name.as_str().split("::"));
    let (first, second) = (names.next()?, names.next()?);
    let mut path = String::from(first);
    for component in std::iter::once(second).chain(names) {
        path.push_str("::");
        path.push_str(component);
    }
    Some(path.into_boxed_str())
}

/// Typing sees the program with every bundled library and does not know what
/// an entry reaches, so such a call is not refused here: it is a row of the
/// declaration, raised by whoever demands that declaration. A call of a bare
/// name with no visible declaration is an error in every program and its row
/// says so (`DeferredRequest::UndeclaredCallName`); other unserved selections
/// stay requests. Resolution retains absence at each exact occurrence; typing
/// never asks unrelated declarations to reinterpret it. A missing value name
/// is the same error (`DeferredRequest::UndeclaredValueName`). A
/// terminal call is examined for the machines of this cohort only, as before.
/// A request in an expression no declaration owns has no reader to raise it
/// and still refuses here.
#[cfg(test)]
pub(crate) fn defer_unbound_calls(
    program: &mut TypedTrees,
    frontier: usize,
    completed: &[SymbolHandle],
) -> Result<(), Diagnostic> {
    let cohort = crate::lowerer::TypingCohort::for_machines(frontier, completed);
    let mut owners = crate::expressions::operand_owners::CohortOperandOwners::full(program);
    defer_unbound_calls_in_cohort(program, &cohort, &mut owners)
}

pub(crate) fn defer_unbound_calls_in_cohort(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
) -> Result<(), Diagnostic> {
    use crate::source_state::statement::TransitionTargetNode;
    let mut in_expressions = Vec::new();
    // Each row retains resolution's scoped outcome until its owner is known.
    let mut in_declarations = Vec::new();
    let mut closed_selections = Vec::new();
    let mut byte_domain_clauses;
    let rows: Vec<_>;
    {
        let program = &*program;
        let targets = DeclaredCallTargets::new(program);
        // These clauses already have the compiler's primitive byte meaning.
        // Keep every other unbound call for its ordinary declaration reader.
        byte_domain_clauses = program
            .domain_definitions()
            .iter()
            .skip(cohort.domain_definitions)
            .filter_map(|domain| {
                let predicate = crate::source_state::byte_predicates::primitive_byte_slice_domain(
                    program,
                    domain.symbol,
                )?;
                match program.proof_facts.span_or_empty(domain.facts).as_array() {
                    Some([crate::source_state::domain::ProofFact::Expression(expression)]) => {
                        Some((*expression, predicate))
                    }
                    _ => None,
                }
            })
            .collect::<Vec<_>>();
        if byte_domain_clauses.len() > 1 {
            if !byte_domain_clauses
                .is_sorted_by_key(|(handle, _)| (handle.arena_index(), handle.generation()))
            {
                byte_domain_clauses.sort_unstable_by_key(|(handle, _)| {
                    (handle.arena_index(), handle.generation())
                });
            }
            byte_domain_clauses.dedup();
        }
        for (handle, expression) in program
            .expression_table
            .iter_expressions_from(cohort.typed_expressions + 1)
        {
            if let ExpressionNode::Name(path) = expression {
                if !path.symbol.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && program.expression_table.unresolved_name(handle)
                        == crate::source_symbols::UnresolvedName::NoVisibleDeclaration
                {
                    in_expressions.push((
                        handle,
                        DeferredRequest::UndeclaredValueName,
                        crate::source_symbols::UnresolvedName::NoVisibleDeclaration,
                        None,
                    ));
                }
                continue;
            }
            let ExpressionNode::Call(call) = expression else {
                continue;
            };
            if !byte_domain_clauses.is_empty()
                && byte_domain_clauses
                    .binary_search_by_key(
                        &(handle.arena_index(), handle.generation()),
                        |(handle, _)| (handle.arena_index(), handle.generation()),
                    )
                    .is_ok()
            {
                continue;
            }
            if call.runtime_call.is_some() {
                program
                    .declared_callable_expression_type_reference(handle)
                    .map_err(|reason| {
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    })?;
                continue;
            }
            // `size_of::<T>()` and `align_of::<T>()` name no declaration by
            // construction: typing recognized the compiler-known query and
            // retained its operand, and Terminal Psi production reads that
            // request as a layout observation. It is not a call awaiting a
            // target.
            if call.layout_query.is_some() {
                continue;
            }
            if call.callback_result_relation.is_valid() {
                if program
                    .retained_static_machine_contract(call.callback_result_relation)
                    .is_none()
                {
                    return Err(Diagnostic::error(
                        "callback result relation `F::ensures(...)` requires a static callback binder with a complete signature",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::ProofOnlyInRuntimePosition));
                }
                continue;
            }
            let receiver = if !call.receiver.is_valid() {
                CallReceiver::Absent
            } else if let ExpressionNode::Name(path) =
                program.expression_table.expression(call.receiver)
            {
                CallReceiver::Named(path.symbol)
            } else {
                CallReceiver::Value
            };
            if let Some(request) = targets.unserved(call.target_symbol, receiver) {
                // A compiler operation the call was recognized as, or a
                // selection bound some other way, is not a bare name.
                let authored = !call.static_machine_parameter.is_valid()
                    && call.static_requirement_dispatch.is_none()
                    && call.authored_call_binding.is_none()
                    && call.quotient_operation.is_none()
                    && call.private_layout_operation.is_none()
                    && call.installed_interrupt_operation.is_none()
                    && call.layout_query.is_none()
                    && call.native_code_layout.is_none();
                let request = case_call(program, request, receiver, call.target.as_str(), authored);
                let bare = if authored {
                    program.expression_table.unresolved_name(handle)
                } else {
                    Default::default()
                };
                let path = if !call.receiver.is_valid() {
                    unbound_call_path(bare, false, &[], Some(&call.target))
                } else if let ExpressionNode::Name(path) =
                    program.expression_table.expression(call.receiver)
                {
                    unbound_call_path(
                        bare,
                        path.head_symbol.is_valid() || path.symbol.is_valid(),
                        program.expression_table.name_path_members(path.members),
                        Some(&call.target),
                    )
                } else {
                    None
                };
                in_expressions.push((handle, request, bare, path));
            }
            if targets.named_expression_call(call)
                && let Some(occurrence) = call.authored_call_selection
            {
                closed_selections.push((occurrence, call.target_symbol));
            }
        }
        for (ordinal, machine) in program.machines().iter().enumerate() {
            if !cohort.owns_machine(ordinal, machine.symbol) {
                continue;
            }
            for state in program.machine_states(machine) {
                for span in program.body_statement_spans(state.statement_nodes) {
                    for statement in program.statement_table.statements(span) {
                        if let Some(call) = statement.as_call() {
                            if let Some(binding) = call.runtime_call {
                                program
                                    .declared_callable_contract(binding.contract)
                                    .map_err(|reason| {
                                        Diagnostic::error(reason).with_refusal_kind(
                                            diagnostics::TypingRefusalKind::TypingStateDefect,
                                        )
                                    })?;
                                let is_finite_family = program
                                    .finite_callable_family(binding.contract)
                                    .is_ok_and(|family| family.is_some());
                                if !program.expression_table.expression_is_valid(binding.callee)
                                    || call.target_symbol.is_valid()
                                    || call.receiver_symbol.is_valid()
                                    || call.receiver_root_symbol.is_valid()
                                    || !program
                                        .statement_table
                                        .name_path_members(call.receiver)
                                        .is_empty()
                                    || call.static_machine_parameter.is_valid()
                                    || call.static_requirement_dispatch.is_some()
                                    || (!is_finite_family
                                        && call.authored_machine_application.is_valid())
                                    || (!is_finite_family && !call.machine_arguments.is_empty())
                                {
                                    return Err(crate::unavailable_judgment(
                                        "conflicting runtime statement-call metadata",
                                    ));
                                }
                                continue;
                            }
                            let receiver = if program
                                .statement_table
                                .name_path_members(call.receiver)
                                .is_empty()
                            {
                                CallReceiver::Absent
                            } else {
                                CallReceiver::Named(call.receiver_symbol)
                            };
                            if let Some(request) = targets.unserved(call.target_symbol, receiver) {
                                let authored = call.installed_interrupt_operation.is_none()
                                    && !call.static_machine_parameter.is_valid()
                                    && call.static_requirement_dispatch.is_none();
                                let request = case_call(
                                    program,
                                    request,
                                    receiver,
                                    call.target.as_str(),
                                    authored,
                                );
                                let bare = if authored {
                                    call.unresolved_name
                                } else {
                                    Default::default()
                                };
                                let path = unbound_call_path(
                                    bare,
                                    call.receiver_root_symbol.is_valid()
                                        || call.receiver_symbol.is_valid(),
                                    program.statement_table.name_path_members(call.receiver),
                                    Some(&call.target),
                                );
                                in_declarations.push((
                                    machine.symbol,
                                    request,
                                    call.source_span,
                                    bare,
                                    path,
                                ));
                            }
                            if targets.named_call(call.target_symbol, receiver)
                                && let Some(occurrence) = call.authored_call_selection
                            {
                                closed_selections.push((occurrence, call.target_symbol));
                            }
                        }
                        let Some(transition) = statement.as_transition() else {
                            continue;
                        };
                        for target in transition.targets() {
                            let TransitionTargetNode::Named {
                                path,
                                source_span,
                                static_machine_parameter,
                                ..
                            } = program.statement_table.transition_target(target)
                            else {
                                continue;
                            };
                            // Keep the exact named call for the lowered checker. It
                            // binds the arguments/result and emits every callee
                            // requirement at this terminal call. Unbound or value-based
                            // dispatch still needs its real selected correspondence.
                            let receiver = if path.receiver_symbol.is_valid() {
                                CallReceiver::Named(path.receiver_symbol)
                            } else {
                                CallReceiver::Absent
                            };
                            if let Some(request) = targets.unserved(path.symbol, receiver) {
                                let bare = if !static_machine_parameter.is_valid() {
                                    path.unresolved_name
                                } else {
                                    Default::default()
                                };
                                let qualified = unbound_call_path(
                                    bare,
                                    path.head_symbol.is_valid() || path.receiver_symbol.is_valid(),
                                    program.statement_table.name_path_members(path.members),
                                    None,
                                );
                                in_declarations.push((
                                    machine.symbol,
                                    request,
                                    *source_span,
                                    bare,
                                    qualified,
                                ));
                            }
                        }
                    }
                }
            }
        }
        if !in_expressions.is_empty() {
            owners.ensure(program, cohort);
            for (handle, request, bare, path) in in_expressions {
                let source_span = program.expression_table.source_span(handle);
                let mut owned = false;
                for owner in owners
                    .expression_owners(handle)
                    .filter(|owner| owner.is_valid())
                {
                    owned = true;
                    // Lexicographic measure components name record field paths
                    // (e.g. `outer`, `inner.remaining`) or builtin view spellings
                    // (`Slice::Length`) rather than module-scope value bindings;
                    // stage 05 validates them against the owner record or view table.
                    if request == DeferredRequest::UndeclaredValueName
                        && program.symbols.get(owner).kind == symbols::SymbolKind::Measure
                        && program
                            .measures()
                            .iter()
                            .any(|measure| measure.symbol == owner && measure.lexicographic)
                    {
                        continue;
                    }
                    in_declarations.push((owner, request, source_span, bare, path.clone()));
                }
                if !owned {
                    return Err(Diagnostic::error(format!(
                        "no product route yet: an expression outside every declaration is one {}",
                        request.construct()
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::NoProductRoute)
                    .with_source_span(source_span));
                }
            }
        }
        rows = in_declarations
            .into_iter()
            .map(|(declaration, request, source_span, bare, path)| {
                let undeclared = matches!(
                    request,
                    DeferredRequest::UnresolvedCallTarget | DeferredRequest::ReceiverCallSelection
                ) && bare
                    == crate::source_symbols::UnresolvedName::NoVisibleDeclaration;
                let request = if undeclared {
                    DeferredRequest::UndeclaredCallName
                } else {
                    request
                };
                (declaration, request, source_span, bare, path)
            })
            .collect();
    }
    for (expression, predicate) in byte_domain_clauses {
        complete_byte_domain_selection(program, expression, predicate)?;
    }
    if !closed_selections.is_empty() {
        use crate::source_state::{
            AuthoredDeclarationSelectionKind as Kind,
            AuthoredDeclarationSelectionLateBinding as Binding,
            AuthoredDeclarationSelectionTarget as Target,
        };
        for (occurrence, target) in closed_selections {
            let selection = program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error("named operation call lost its authored selection")
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                        )
                })?;
            let span = selection.source_span();
            // An infix call retains its operator occurrence. Operator formation
            // has already resolved it to this exact declaration.
            if selection.kind() == Kind::Operator
                && selection
                    .target()
                    .as_resolved()
                    .is_some_and(|selected| selected.selected_symbol() == target)
            {
                continue;
            }
            if selection.kind() != Kind::Call {
                return Err(
                    Diagnostic::error("named operation call has a non-call selection")
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                        )
                        .with_source_span(span),
                );
            }
            match selection.target() {
                Target::Resolved(actual) if actual.selected_symbol() == target => continue,
                // Resolution names a trait binder's evidence child, while
                // typing names the requirement that child stands for.
                Target::Resolved(actual)
                    if program
                        .evidence_requirement_declaration(actual.selected_symbol())
                        .ok()
                        .flatten()
                        .is_some_and(|requirement| requirement.symbol == target) =>
                {
                    continue;
                }
                Target::LateBound(Binding::CheckedCall) => {}
                _ => {
                    return Err(Diagnostic::error(
                        "named operation call has contradictory selection custody",
                    )
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                    )
                    .with_source_span(span));
                }
            }
            program
                .finalize_late_bound_authored_declaration_selection(
                    occurrence,
                    Binding::CheckedCall,
                    target,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "named operation call lost its closed choice: {error:?}"
                    ))
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                    )
                    .with_source_span(span)
                })?;
        }
    }
    for (declaration, request, source_span, lookup, path) in rows {
        if lookup == crate::source_symbols::UnresolvedName::NoVisibleDeclaration {
            program.record_missing_name(declaration, request, source_span, path);
        } else {
            program.record_deferred_refusal(declaration, request, source_span);
        }
    }
    Ok(())
}

/// Complete the source occurrence only after its exact domain clause has
/// acquired a primitive byte meaning. The ledger is output of that formation,
/// never the reason an unresolved call is treated as a primitive.
pub(super) fn complete_byte_domain_selection(
    program: &TypedTrees,
    expression: ExpressionHandle,
    predicate: crate::source_state::byte_predicates::ByteSequencePredicate,
) -> Result<(), Diagnostic> {
    use crate::source_state::AuthoredDeclarationSelectionKind as Kind;
    let span = program.expression_table.source_span(expression);
    let fail = |reason: &str| {
        Diagnostic::error(format!(
            "primitive byte-domain call {expression:?}: {reason}"
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
        .with_source_span(span)
    };
    let call = program
        .expression_table
        .call_node(expression)
        .ok_or_else(|| fail("lost its formed call"))?;
    let mut occurrence = None;
    for attached in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        let row = program
            .authored_declaration_selections()
            .get(attached)
            .ok_or_else(|| fail("lost its attached authored occurrence"))?;
        if row.kind() != Kind::Call {
            continue;
        }
        if occurrence
            .replace(attached)
            .is_some_and(|previous| previous != attached)
        {
            return Err(fail("retains multiple authored Call occurrences"));
        }
    }
    if call.authored_call_selection != occurrence {
        return Err(fail("does not retain its own attached Call occurrence"));
    }
    // The primitive meaning belongs to the authenticated declaration, not an
    // unbound spelling. The ordinary resolved Call row remains its custody;
    // rewriting it to a synthetic intrinsic would erase the actual selection.
    let Some((actual, _)) =
        crate::source_state::byte_predicates::byte_predicate_call(program, expression)
    else {
        return Err(fail("changes its selected primitive or declaration"));
    };
    if actual != predicate {
        return Err(fail("changes its selected primitive or declaration"));
    }
    // byte_predicate_call checked this exact occurrence's Resolved declaration
    // against the sealed Core schema. Unknown or late-bound rows cannot acquire
    // primitive meaning here; ordinary selection must complete them first.
    Ok(())
}

/// A call typing left without a declared target and qualified by a data
/// declaration. Written `Sum::Case(..)`, its name is one of that
/// declaration's cases (`DeferredRequest::CaseCalledAsMachine`). Written
/// `Data::name(..)` with a name that resolves to nothing, and not recognized
/// as a compiler operation, it names a machine data cannot own
/// (`DeferredRequest::MachineCalledOnData`). Both are errors in every
/// program; any other request is returned as it came.
pub(super) fn case_call(
    program: &TypedTrees,
    request: DeferredRequest,
    receiver: CallReceiver,
    written: &str,
    authored: bool,
) -> DeferredRequest {
    let CallReceiver::Named(owner) = receiver else {
        return request;
    };
    if !owner.is_valid() || program.symbols.get(owner).kind != SymbolKind::Data {
        return request;
    }
    let names_case = matches!(
        request,
        DeferredRequest::UnresolvedCallTarget | DeferredRequest::UncallableCallTarget
    ) && program
        .symbols
        .find_child_by_name_and_kind(owner, written, SymbolKind::Variant)
        .is_some();
    if names_case {
        DeferredRequest::CaseCalledAsMachine
    } else if authored && request == DeferredRequest::UnresolvedCallTarget {
        DeferredRequest::MachineCalledOnData
    } else {
        request
    }
}
