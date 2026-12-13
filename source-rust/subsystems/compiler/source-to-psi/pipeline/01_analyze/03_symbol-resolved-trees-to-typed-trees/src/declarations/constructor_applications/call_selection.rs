//! Selecting and inferring call candidates, closed call families, and call-result selections.

use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use super::expression_owner;
use super::inference::{infer_at_destination, infer_operand_bindings_recording};
use super::operand_types::unify;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceHandle;

/// Every call position asks the same application question; only its operand
/// arenas and the place where the answer is retained differ.
pub(super) struct CallInput {
    pub(super) target: SymbolHandle,
    pub(super) trait_receiver: SymbolHandle,
    pub(super) name: Identifier,
    pub(super) application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub(super) explicit: bool,
    pub(super) ordinary: bool,
    /// A nominal call whose only non-positional operands are written type
    /// arguments (`quiet::<f32>(value)`).
    pub(super) explicit_nominal: bool,
    pub(super) selection: Option<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
    pub(super) source_span: source_text::SourceSpan,
    pub(super) arguments: Vec<ExpressionHandle>,
    pub(super) expected_result: Option<TypeReferenceHandle>,
    pub(super) binding: Option<crate::declaration_selection::ResolvedAuthoredCallBinding>,
}

impl CallInput {
    pub(super) fn expression(
        program: &TypedTrees,
        expression: ExpressionHandle,
        expected_result: Option<TypeReferenceHandle>,
    ) -> Option<Self> {
        let call = program.expression_table.call_node(expression)?;
        let trait_receiver = if call.selects_only_nominal_route()
            && call.carries_only_positional_arguments()
            && !call.requirement_application.is_valid()
        {
            program
                .expression_table
                .name_path_node(call.receiver)
                .map(|path| path.symbol)
                .filter(|&symbol| {
                    symbol.is_valid()
                        && program.symbols.symbols().nodes().is_valid(symbol)
                        && program.symbols.get(symbol).kind == symbols::SymbolKind::Trait
                        && program.trait_definition_by_symbol(symbol).is_some()
                })
                .unwrap_or_default()
        } else {
            SymbolHandle::invalid()
        };
        Some(CallInput {
            target: call.target_symbol,
            trait_receiver,
            name: call.target.clone(),
            application: call.authored_machine_application,
            explicit: !call.machine_arguments.is_empty(),
            ordinary: call.is_ordinary_positional_call(),
            explicit_nominal: !call.receiver.is_valid()
                && !call.static_machine_parameter.is_valid()
                && call.selects_only_nominal_route()
                && call.evidence_arguments.is_empty(),
            selection: call.authored_call_selection,
            source_span: program.expression_table.source_span(expression),
            expected_result,
            binding: call.authored_call_binding,
            arguments: program
                .expression_table
                .expression_handles(call.arguments)
                .to_vec(),
        })
    }
}

/// The existing destination walk owns this source-scoped selection context.
/// It chooses a result-domain overload; it grants no domain membership.
pub(crate) struct CallResultSelections<'a> {
    source: &'a crate::source_resolved::SymbolResolvedTrees,
    owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
}

impl<'a> CallResultSelections<'a> {
    pub(crate) fn new(
        source: &'a crate::source_resolved::SymbolResolvedTrees,
        owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
    ) -> Self {
        Self { source, owners }
    }

    pub(crate) fn source(&self) -> &'a crate::source_resolved::SymbolResolvedTrees {
        self.source
    }

    /// Return a carrier-bearing type for an unreceived call expression so an
    /// enclosing domain-only cast (`call() as =Keep -Remove`) can resolve its
    /// named input domains without borrowing any outer destination.
    pub(crate) fn unreceived_call_carrier(
        &self,
        program: &TypedTrees,
        expression: ExpressionHandle,
    ) -> Option<(SymbolHandle, TypeReferenceHandle)> {
        let owner = expression_owner(program, self.owners, expression)?;
        let call = program.expression_table.call_node(expression)?;
        if call.target_symbol.is_valid() {
            let declared =
                crate::types::typing_queries::declared_expression_type(program, owner, expression)?;
            return declared.is_valid().then_some((owner, declared));
        }
        if !call.is_ordinary_positional_call() {
            return None;
        }
        let argument_count = program
            .expression_table
            .expression_handles(call.arguments)
            .len();
        let source_span = program.expression_table.source_span(expression);
        let candidates = source_call_candidates(program, owner, call.target.as_str(), source_span)?;
        let mut selected = None;
        for candidate in candidates {
            let machine = program.machine_by_symbol(candidate)?;
            if !program.machine_type_parameters(machine).is_empty()
                || machine.has_data_owner()
                || program.symbols.get(candidate).declaration_owner.is_valid()
            {
                return None;
            }
            let state = program.machine_states(machine).first()?;
            if program.state_parameters(state).len() != argument_count
                || !state.return_type.is_valid()
            {
                continue;
            }
            let carrier = bare_carrier_identity(program, state.return_type)?;
            match selected {
                None => selected = Some((state.return_type, carrier)),
                Some((_, expected)) if expected == carrier => {}
                Some(_) => return None,
            }
        }
        selected.map(|(return_type, _)| (owner, return_type))
    }

    pub(crate) fn select(
        &self,
        program: &mut TypedTrees,
        expression: ExpressionHandle,
        expected: Option<TypeReferenceHandle>,
        mutated: &mut Vec<ExpressionHandle>,
    ) -> Result<(), Diagnostic> {
        let Some(caller) = expression_owner(program, self.owners, expression) else {
            return Ok(());
        };
        let Some(mut input) = CallInput::expression(program, expression, expected) else {
            return Ok(());
        };
        let previous = input.target;
        let application = select_and_infer_call(self.source, program, &mut input, caller, mutated)?;
        if application.is_some() || input.target != previous {
            mutated.push(expression);
        }
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) {
            call.target_symbol = input.target;
            if let Some(application) = application {
                call.authored_machine_application = application;
            }
        }
        Ok(())
    }

    /// Expected operand types determined by explicit arguments and/or matching
    /// a generic call's declared result against `expected` (including domains).
    /// Parameters whose types still depend on an undetermined binder are omitted.
    pub(crate) fn operand_destinations(
        &self,
        program: &mut TypedTrees,
        expression: ExpressionHandle,
        expected: Option<TypeReferenceHandle>,
    ) -> Result<Vec<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>, Diagnostic> {
        let Some(call_node) = program.expression_table.call_node(expression) else {
            return Ok(Vec::new());
        };
        let target_symbol = call_node.target_symbol;
        let application = call_node.authored_machine_application;
        if !target_symbol.is_valid() && !application.is_valid() {
            return Ok(Vec::new());
        }
        let arguments_span = call_node.arguments;
        let source_span = program.expression_table.source_span(expression);
        let argument_count = program
            .expression_table
            .expression_handles(arguments_span)
            .len();
        let (owner, parameters, formal_types, result) = if target_symbol.is_valid()
            && let Some((owner, signature)) = program.trait_machine_signature(target_symbol)
        {
            if !owner.type_parameters.is_empty()
                || !owner.lifetime_parameters.is_empty()
                || !signature.lifetime_parameters.is_empty()
                || signature.type_parameters.is_empty()
            {
                return Ok(Vec::new());
            }
            let formals = program.state_signature_parameters(signature);
            if formals.len() != argument_count {
                return Ok(Vec::new());
            }
            (
                signature.symbol,
                program.state_signature_type_parameters(signature).to_vec(),
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .collect::<Vec<_>>(),
                signature.return_type,
            )
        } else {
            let target = if application.is_valid() {
                program
                    .expression_table
                    .static_machine_application(application)
                    .binding_declaration
            } else {
                target_symbol
            };
            let Some(machine) = program.machine_by_own_or_state_symbol(target) else {
                return Ok(Vec::new());
            };
            if machine.type_parameters.is_empty() && machine.conformance_bounds.is_empty() {
                return Ok(Vec::new());
            }
            let parameters = program.machine_callable_parameters(machine);
            let state = if target_symbol == machine.symbol {
                program.machine_states(machine).first()
            } else {
                (target_symbol.is_valid()
                    && program.symbols.symbols().nodes().is_valid(target_symbol)
                    && program.symbols.get(target_symbol).kind == symbols::SymbolKind::State)
                    .then(|| {
                        program.state_by_symbol(target_symbol).filter(|state| {
                            program.symbols.get(state.symbol).parent == machine.symbol
                        })
                    })
                    .flatten()
                    .or_else(|| program.machine_states(machine).first())
            };
            let Some(state) = state else {
                return Ok(Vec::new());
            };
            let formals = program.state_parameters(state);
            if formals.len() != argument_count {
                return Ok(Vec::new());
            }
            (
                machine.symbol,
                parameters,
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .collect::<Vec<_>>(),
                state.return_type,
            )
        };
        let mut substitutions = Vec::with_capacity(parameters.len());
        let supplied_len = if application.is_valid() {
            let supplied_len = program
                .expression_table
                .static_machine_application_arguments(application)
                .len();
            for (index, parameter) in parameters.iter().enumerate().take(supplied_len) {
                let argument = program
                    .expression_table
                    .static_machine_application_arguments(application)[index]
                    .clone();
                if let Ok(reference) = program.static_operand_type_reference(&argument) {
                    substitutions.push((parameter.symbol, reference));
                }
            }
            supplied_len
        } else {
            0
        };
        if let Some(omitted) = parameters.get(supplied_len..)
            && !omitted.is_empty()
            && let Some(expected) = expected
            && program.type_reference_table.contains_type_reference(result)
            && program
                .type_reference_table
                .contains_type_reference(expected)
        {
            let mut inferred = vec![None; omitted.len()];
            unify(program, result, expected, omitted, &mut inferred)
                .map_err(|error| error.with_source_span(source_span))?;
            for (parameter, binding) in omitted.iter().zip(inferred) {
                if let Some(reference) = binding {
                    substitutions.push((parameter.symbol, reference));
                }
            }
        }
        if substitutions.is_empty() {
            return Ok(Vec::new());
        }
        let unbound: Vec<_> = parameters
            .iter()
            .map(|parameter| parameter.symbol)
            .filter(|symbol| !substitutions.iter().any(|(bound, _)| bound == symbol))
            .collect();
        let mut results = Vec::new();
        for (index, formal_type) in formal_types.into_iter().enumerate() {
            if !program
                .type_reference_table
                .contains_type_reference(formal_type)
            {
                continue;
            }
            if !unbound.is_empty() {
                let dependencies =
                    crate::source_state::references::collect_type_symbol_dependencies(
                        program,
                        formal_type,
                    );
                if dependencies.iter().any(|symbol| unbound.contains(symbol)) {
                    continue;
                }
            }
            let argument = program.expression_table.expression_handles(arguments_span)[index];
            let substituted = program
                .apply_callable_type(formal_type, &substitutions, &[], owner)
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_source_span(source_span)
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
            results.push((argument, substituted, owner));
        }
        Ok(results)
    }
}

pub(super) fn select_and_infer_call(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    call: &mut CallInput,
    caller: SymbolHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<
    Option<crate::source_state::static_applications::StaticMachineApplicationHandle>,
    Diagnostic,
> {
    let Some(target) = ordinary_call_target(source, program, call, caller, mutated)? else {
        return infer_call(program, call, caller, mutated);
    };
    call.target = target;
    let application = infer_call(program, call, caller, mutated)?;
    if application.is_none()
        && program
            .trait_machine_signature(target)
            .is_some_and(|(_, signature)| !signature.type_parameters.is_empty())
    {
        // Even the last remaining generic declaration needs a complete application.
        call.target = SymbolHandle::invalid();
        return Ok(None);
    }
    if let Some(occurrence) = call.selection {
        crate::expressions::call_and_product_selections::bind_generated_call_selection(
            program, occurrence, target,
        )?;
    }
    Ok(application)
}

fn ordinary_call_target(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    call: &CallInput,
    caller: SymbolHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<Option<SymbolHandle>, Diagnostic> {
    // Token operators are already selected by their operand types. A later
    // walk sees their lowered call form, but its result keeps that selection.
    if call
        .selection
        .and_then(|id| program.authored_declaration_selections().get(id))
        .is_some_and(|selection| {
            selection.kind() == AuthoredDeclarationSelectionKind::Operator
                && selection
                    .target()
                    .as_resolved()
                    .is_some_and(|target| target.selected_symbol() == call.target)
        })
    {
        return Ok(None);
    }
    if call.target.is_valid()
        && call.ordinary
        && let Some(machine) = program.machine_by_own_or_state_symbol(call.target)
        && program.machine_type_parameters(machine).is_empty()
        && !machine.has_data_owner()
        && !program
            .symbols
            .get(machine.symbol)
            .declaration_owner
            .is_valid()
        && let Some(state) = if call.target == machine.symbol {
            program.machine_states(machine).first()
        } else {
            program
                .state_by_symbol(call.target)
                .or_else(|| program.machine_states(machine).first())
        }
    {
        let actual = program.normalized_result_dispatch_set(state.return_type);
        let expected = program.normalized_result_dispatch_set(
            call.expected_result
                .unwrap_or_else(TypeReferenceHandle::invalid),
        );
        if actual != expected {
            program.record_deferred_refusal_with_detail(
                caller,
                crate::source_state::deferred_refusals::DeferredRequest::CallResultDomainMismatch,
                call.source_span,
                format!(
                    "declared result domains `{}`; expected `{}`",
                    actual.identity(),
                    expected.identity()
                ),
            );
        }
        return Ok(None);
    }
    let source_owner = if program.symbols.get(caller).kind == symbols::SymbolKind::State {
        program.symbols.get(caller).parent
    } else {
        caller
    };
    // The declared input retains trait-default lexical context before typing
    // drops that template-only field. An unresolved bare call there still needs
    // its public requirement dispatcher, not an unrelated root declaration.
    let ordinary_scope = call.name.as_str().contains("::")
        || source.machine(source_owner).is_some_and(|owner| {
            owner.trait_default_origin.trait_source.is_empty()
                && !owner.trait_default_origin.declaring_trait.is_valid()
        });
    // `quiet::<f32>(value)` over a family of generic overloads: the written
    // type arguments do not name one declaration, so the operand types do.
    let explicit_arity = if call.application.is_valid() {
        let application = program
            .expression_table
            .static_machine_application(call.application);
        if application.registration_operation.is_valid() {
            return Ok(None);
        }
        Some(
            program
                .expression_table
                .static_machine_application_arguments(call.application)
                .len(),
        )
    } else {
        None
    };
    let conformance_candidates = if !call.target.is_valid()
        && call.binding.is_none()
        && explicit_arity.is_none()
        && !call.trait_receiver.is_valid()
        && call.ordinary
        && !call.name.as_str().contains("::")
    {
        conformance_requirement_candidates(source, program, source_owner, call.name.as_str())
    } else {
        None
    };
    if !call.target.is_valid()
        && call.binding.is_none()
        && match explicit_arity {
            None => {
                call.trait_receiver.is_valid()
                    || conformance_candidates.is_some()
                    || (call.ordinary && ordinary_scope)
            }
            Some(_) => call.explicit_nominal && ordinary_scope,
        }
    {
        let selected = select_overload(
            program,
            call,
            caller,
            call.expected_result,
            explicit_arity,
            conformance_candidates,
            mutated,
        )?;
        // The written application now names its declaration, as it does
        // when the name resolves to one machine.
        if let Some(target) = selected
            && explicit_arity.is_some()
        {
            program
                .expression_table
                .static_machine_application_mut(call.application)
                .registration_operation = target;
        }
        return Ok(selected);
    }
    Ok(None)
}

pub(super) fn infer_call(
    program: &mut TypedTrees,
    call: &mut CallInput,
    caller: SymbolHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<
    Option<crate::source_state::static_applications::StaticMachineApplicationHandle>,
    Diagnostic,
> {
    let supplied_len = if call.application.is_valid() {
        program
            .expression_table
            .static_machine_application_arguments(call.application)
            .len()
    } else if call.explicit {
        // A different source context owns arguments that were not retained
        // as an ordinary application.
        return Ok(None);
    } else {
        0
    };
    let (omitted, formal_types, result) =
        if let Some((owner, signature)) = program.trait_machine_signature(call.target) {
            if !owner.type_parameters.is_empty()
                || !owner.lifetime_parameters.is_empty()
                || !signature.lifetime_parameters.is_empty()
            {
                return Ok(None);
            }
            let parameters = program.state_signature_type_parameters(signature);
            let formals = program.state_signature_parameters(signature);
            if formals.len() != call.arguments.len() || supplied_len >= parameters.len() {
                return Ok(None);
            }
            let omitted = parameters.slice(supplied_len..parameters.len());
            if omitted.iter().any(|parameter| {
                !matches!(
                    parameter.kind,
                    TypeParameterKind::Type
                        | TypeParameterKind::Const { .. }
                        | TypeParameterKind::Value { .. }
                )
            }) {
                return Ok(None);
            }
            (
                omitted.to_vec(),
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .collect::<Vec<_>>(),
                signature.return_type,
            )
        } else {
            // The retained declaration owns the written prefix. Complete
            // that application before specialization asks for its bindings.
            if !call.application.is_valid() {
                return Ok(None);
            }
            let application = program
                .expression_table
                .static_machine_application(call.application);
            let Some(machine) = program.machine_by_symbol(application.binding_declaration) else {
                return Ok(None);
            };
            if machine.type_parameters.len() <= supplied_len {
                return Ok(None);
            }
            let state = if call.target == machine.symbol {
                program.machine_states(machine).first()
            } else {
                program
                    .state_by_symbol(call.target)
                    .filter(|state| program.symbols.get(state.symbol).parent == machine.symbol)
            };
            let Some(state) = state else {
                return Ok(None);
            };
            let formals = program.state_parameters(state);
            if formals.len() != call.arguments.len() {
                return Ok(None);
            }
            let parameters = program.machine_callable_parameters(machine);
            let Some(omitted) = parameters.get(supplied_len..) else {
                return Ok(None);
            };
            if omitted.is_empty()
                || omitted.iter().any(|parameter| {
                    !matches!(
                        parameter.kind,
                        TypeParameterKind::Type
                            | TypeParameterKind::Const { .. }
                            | TypeParameterKind::Value { .. }
                    )
                })
            {
                return Ok(None);
            }
            (
                omitted.to_vec(),
                formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .collect::<Vec<_>>(),
                state.return_type,
            )
        };
    let mut inferred = vec![None; omitted.len()];
    let mut active = Vec::new();
    for (formal_type, argument) in formal_types.into_iter().zip(call.arguments.iter().copied()) {
        // A declared bracket operator can return a different type from the
        // collection element. Read the result in this caller's scope.
        let indexed_type = if program.expression_table.indexed_node(argument).is_some() {
            crate::expressions::operator_calls::indexed_argument_type(program, caller, argument)?
        } else {
            None
        };
        if let Some(actual) = indexed_type {
            super::inference::bind_inferred_operand(
                program,
                formal_type,
                actual,
                &omitted,
                &mut inferred,
            )
        } else {
            active.clear();
            infer_operand_bindings_recording(
                program,
                formal_type,
                argument,
                &omitted,
                &mut inferred,
                &mut active,
                Some(mutated),
            )
        }
        .map_err(|error| error.with_source_span(call.source_span))?;
    }
    // A borrowed view can name its type only in the result. Its destination
    // then supplies the argument that the operands leave open.
    if let Some(expected) = call.expected_result
        && inferred.iter().any(Option::is_none)
        && program.type_reference_table.contains_type_reference(result)
        && program
            .type_reference_table
            .contains_type_reference(expected)
    {
        unify(program, result, expected, &omitted, &mut inferred)
            .map_err(|error| error.with_source_span(call.source_span))?;
    }
    let Some(inferred) = inferred.into_iter().collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    let mut arguments = if call.application.is_valid() {
        program
            .expression_table
            .static_machine_application_arguments(call.application)
            .to_vec()
    } else {
        Vec::with_capacity(inferred.len())
    };
    arguments.extend(
        inferred
            .into_iter()
            .map(|type_reference| StaticMachineArgument {
                type_reference,
                ..Default::default()
            }),
    );
    let application = if call.application.is_valid() {
        program
            .expression_table
            .set_static_machine_application_arguments(call.application, &arguments);
        call.application
    } else {
        let application = program.expression_table.retain_static_machine_application(
            call.target,
            call.name.clone(),
            &arguments,
        );
        program
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = caller;
        application
    };
    Ok(Some(application))
}

/// The complete family allowed by this exact occurrence's ordinary source
/// scope. Existence distinguishes an unserved choice from an unknown name;
/// it never supplies a selected body, contract or invocation permission.
/// `None` retains an unserved required-contract scope; an empty family means
/// that no ordinary declaration has the name in this occurrence's scope.
pub(crate) fn source_call_candidates(
    program: &TypedTrees,
    owner: SymbolHandle,
    name: &str,
    source: source_text::SourceSpan,
) -> Option<Vec<SymbolHandle>> {
    use symbols::SymbolKind;
    if !program.symbols.symbols().nodes().is_valid(owner) {
        return None;
    }
    let kinds = &[
        SymbolKind::Machine,
        SymbolKind::Operator,
        SymbolKind::Proposition,
        SymbolKind::MathematicalDefinition,
    ];
    let owner = if program.symbols.get(owner).kind == SymbolKind::State {
        program.symbols.get(owner).parent
    } else {
        owner
    };
    let lexical = program
        .symbols
        .lexical_declaration_candidates(owner, name, kinds);
    if !lexical.is_empty() {
        return Some(lexical);
    }
    if !name.contains("::") {
        // A missing ordinary declaration in a required-contract scope is not
        // permission to borrow an unrelated root name. Its dispatch owner
        // must retain the original public requirement/application first.
        let mut scope = program.symbols.authored_origin(owner);
        for _ in 0..program.symbols.symbols().nodes().len() {
            if !program.symbols.symbols().nodes().is_valid(scope) {
                break;
            }
            let symbol = program.symbols.get(scope);
            if symbol.declaration_owner.is_valid()
                || matches!(symbol.kind, SymbolKind::Trait | SymbolKind::Conformance)
            {
                return None;
            }
            if !matches!(symbol.kind, SymbolKind::Machine | SymbolKind::State) {
                break;
            }
            scope = symbol.parent;
        }
    }
    Some(
        program
            .symbols
            .top_level_candidates_from_source(name, kinds, source),
    )
}

fn collect_visible_traits(
    program: &TypedTrees,
    trait_symbol: SymbolHandle,
    visited: &mut Vec<SymbolHandle>,
) {
    if !trait_symbol.is_valid() || visited.contains(&trait_symbol) {
        return;
    }
    visited.push(trait_symbol);
    let Some(definition) = program.trait_definition_by_symbol(trait_symbol) else {
        return;
    };
    for parent in program
        .trait_requirements(definition)
        .iter()
        .chain(definition.refines.iter())
    {
        collect_visible_traits(program, parent.symbol, visited);
    }
}

/// Sibling requirement rows visible to a bare call inside an inline conformance
/// member or an instantiated trait default (`conformances.md`: "Default bodies
/// call sibling requirements through the same selected map"). Local nested
/// declarations shadow trait requirements; otherwise an overloaded requirement
/// family selects among this implementation's own rows by operand types without
/// escaping to outer free machines.
fn conformance_requirement_candidates(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &TypedTrees,
    caller_machine: SymbolHandle,
    name: &str,
) -> Option<Vec<(SymbolHandle, SymbolHandle)>> {
    use symbols::SymbolKind;
    if !program.symbols.symbols().nodes().is_valid(caller_machine) {
        return None;
    }
    let lexical = program.symbols.lexical_declaration_candidates(
        caller_machine,
        name,
        &[
            SymbolKind::Machine,
            SymbolKind::Operator,
            SymbolKind::Proposition,
            SymbolKind::MathematicalDefinition,
        ],
    );
    if !lexical.is_empty() {
        return None;
    }
    let source_root = source
        .machine(caller_machine)
        .map(|machine| machine.lexical_root(&source.machines))?;
    let root_symbol = source_root.symbol;
    let implementation = owning_conformance_for_realization(program, root_symbol)?;
    let declaring_trait = source_root.trait_default_origin.declaring_trait;
    let allowed_traits = declaring_trait.is_valid().then(|| {
        let mut visible = Vec::new();
        collect_visible_traits(program, declaring_trait, &mut visible);
        visible
    });
    let owner_trait = if declaring_trait.is_valid() {
        declaring_trait
    } else {
        implementation.trait_symbol
    };
    let mut own = Vec::new();
    let mut inherited = Vec::new();
    for row in &implementation.rows {
        if !row.realization_machine.is_valid() || !row.realization_state.is_valid() {
            continue;
        }
        if let Some(allowed) = &allowed_traits
            && !allowed.contains(&row.declaring_trait)
        {
            continue;
        }
        let Some((_, signature)) = program.trait_machine_signature(row.requirement) else {
            continue;
        };
        if signature.name.as_str() != name {
            continue;
        }
        if row.declaring_trait == owner_trait {
            own.push((row.realization_machine, row.realization_state));
        } else {
            inherited.push((row.realization_machine, row.realization_state));
        }
    }
    let rows = if !own.is_empty() { own } else { inherited };
    (!rows.is_empty()).then_some(rows)
}

enum OverloadCandidate {
    TraitRequirement(SymbolHandle),
    ConformanceRow {
        machine: SymbolHandle,
        state: SymbolHandle,
    },
    OrdinaryMachine(SymbolHandle),
}

// A family is not an invocation target. Read every source-visible declaration
// and the whole actual operand list before retaining one exact public header.
// Unsupported members keep the family unresolved; they cannot be discarded to
// make another member win. The lowered checker still judges the selected call.
fn select_overload(
    program: &mut TypedTrees,
    call: &CallInput,
    caller: SymbolHandle,
    expected_result: Option<TypeReferenceHandle>,
    explicit_arity: Option<usize>,
    conformance_candidates: Option<Vec<(SymbolHandle, SymbolHandle)>>,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<Option<SymbolHandle>, Diagnostic> {
    let candidates: Vec<OverloadCandidate> =
        if let Some(owner) = program.trait_definition_by_symbol(call.trait_receiver) {
            if !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty() {
                return Ok(None);
            }
            program
                .trait_machine_signatures(owner)
                .iter()
                .filter(|signature| signature.name == call.name)
                .map(|signature| OverloadCandidate::TraitRequirement(signature.symbol))
                .collect()
        } else if let Some(rows) = conformance_candidates {
            rows.into_iter()
                .map(|(machine, state)| OverloadCandidate::ConformanceRow { machine, state })
                .collect()
        } else {
            let Some(candidates) =
                source_call_candidates(program, caller, call.name.as_str(), call.source_span)
            else {
                return Ok(None);
            };
            candidates
                .into_iter()
                .map(OverloadCandidate::OrdinaryMachine)
                .collect()
        };
    let expected_dispatch = program.normalized_result_dispatch_set(
        expected_result.unwrap_or_else(TypeReferenceHandle::invalid),
    );
    let mut headers = Vec::with_capacity(candidates.len());
    let mut generic_requirement = None;
    let mut operand_types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut excluded_by_operand = |parameters: &[TypeReferenceHandle]| {
        parameters
            .iter()
            .zip(&call.arguments)
            .any(|(formal, argument)| {
                let Some(expected) = fixed_nominal_head(program, *formal) else {
                    return false;
                };
                operand_types
                    .get(program, caller, *argument)
                    .and_then(|actual| fixed_nominal_head(program, actual))
                    .is_some_and(|actual| actual != expected)
            })
    };
    for candidate in candidates {
        let (target_symbol, parameters, result, generic, machine_owner, allow_conformance_owner) =
            match candidate {
                OverloadCandidate::TraitRequirement(symbol) => {
                    let Some((_, signature)) = program.trait_machine_signature(symbol) else {
                        return Ok(None);
                    };
                    (
                        symbol,
                        program.state_signature_parameters(signature),
                        signature.return_type,
                        !signature.type_parameters.is_empty(),
                        None,
                        false,
                    )
                }
                OverloadCandidate::ConformanceRow { machine, state } => {
                    let Some(owner) = program.machine_by_symbol(machine) else {
                        return Ok(None);
                    };
                    let Some(entry) = program
                        .state_by_symbol(state)
                        .or_else(|| program.machine_states(owner).first())
                    else {
                        return Ok(None);
                    };
                    (
                        state,
                        program.state_parameters(entry),
                        entry.return_type,
                        !program.machine_type_parameters(owner).is_empty(),
                        Some(owner),
                        true,
                    )
                }
                OverloadCandidate::OrdinaryMachine(symbol) => {
                    let Some(machine) = program.machine_by_symbol(symbol) else {
                        return Ok(None);
                    };
                    let Some(state) = program.machine_states(machine).first() else {
                        return Ok(None);
                    };
                    (
                        symbol,
                        program.state_parameters(state),
                        state.return_type,
                        !program.machine_type_parameters(machine).is_empty(),
                        Some(machine),
                        false,
                    )
                }
            };
        if parameters.len() != call.arguments.len()
            || program.normalized_result_dispatch_set(result) != expected_dispatch
        {
            continue;
        }
        if machine_owner.is_some_and(|machine| {
            machine.has_data_owner()
                || (!allow_conformance_owner
                    && program
                        .symbols
                        .get(machine.symbol)
                        .declaration_owner
                        .is_valid())
                || !program.machine_callable_identity(machine).is_valid()
        }) {
            return Ok(None);
        }
        if let (Some(arity), Some(machine)) = (explicit_arity, machine_owner) {
            // Written type arguments select among the generic members of
            // their arity. A member whose operands name its own binders
            // needs those bindings to compare, so the family stays open.
            let binders = program.machine_type_parameters(machine);
            if !generic || binders.len() != arity {
                continue;
            }
            if parameters.iter().any(|formal| {
                crate::source_state::references::collect_type_symbol_dependencies(
                    program,
                    formal.type_reference,
                )
                .iter()
                .any(|symbol| binders.iter().any(|binder| binder.symbol == *symbol))
            }) {
                return Ok(None);
            }
            let parameters: Vec<_> = parameters.iter().map(|p| p.type_reference).collect();
            headers.push((target_symbol, parameters));
            continue;
        }
        if explicit_arity.is_some() {
            return Ok(None);
        }
        let parameters: Vec<_> = parameters.iter().map(|p| p.type_reference).collect();
        if generic {
            if excluded_by_operand(&parameters) {
                continue;
            }
            // Free generic machines require a previously retained source application.
            if !call.trait_receiver.is_valid()
                || generic_requirement.replace(target_symbol).is_some()
            {
                return Ok(None);
            }
        } else {
            headers.push((target_symbol, parameters));
        }
    }
    if let Some(requirement) = generic_requirement {
        // A fixed nominal mismatch rules out a sibling without assigning types
        // to its operands. Any surviving sibling keeps the choice open.
        return Ok(headers
            .iter()
            .all(|(_, formals)| excluded_by_operand(formals))
            .then_some(requirement));
    }
    let mut selected = None;
    let mut landed_anonymous = false;
    let mut active = Vec::new();
    for (candidate, parameters) in headers {
        let mut compatible = true;
        let mut anonymous = false;
        for (argument, expected) in call.arguments.iter().zip(&parameters) {
            // An anonymous numeric literal lands at the selected explicit
            // parameter (numeric_values.md, "Literal landing and
            // destinations"); it has no type of its own to compare. Its
            // value is judged where it lands, after selection.
            if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                program, *argument,
            ) && numeric_scalar_destination(program, *expected)
            {
                anonymous = true;
                continue;
            }
            // An operator expression's type is its selected operator's
            // declared result, which constructor inference does not compute.
            active.clear();
            let actual = match infer_at_destination(
                program,
                *argument,
                *expected,
                &mut active,
                Some(mutated),
            )? {
                Some(actual) => Some(actual),
                None => operand_types.get(program, caller, *argument),
            };
            compatible &= actual.is_some_and(|actual| same_closed_type(program, actual, *expected));
        }
        if !compatible {
            continue;
        }
        if selected.is_some_and(|previous| previous != candidate) {
            // Two families admitting the same anonymous literal differ only
            // by where it would land; that choice stays open here.
            if anonymous || landed_anonymous {
                return Ok(None);
            }
            return Err(Diagnostic::error(
                "the complete argument types select more than one declared machine",
            )
            .with_source_span(call.source_span)
            .with_refusal_kind(diagnostics::TypingRefusalKind::CallOverloadAmbiguous));
        }
        selected = Some(candidate);
        landed_anonymous = anonymous;
    }
    Ok(selected)
}

/// A plain fixed integer or float carrier, where an anonymous numeric literal
/// can land without any domain cast.
fn numeric_scalar_destination(program: &TypedTrees, formal: TypeReferenceHandle) -> bool {
    use crate::source_state::types::TypeReferenceNode;
    let types = &program.type_reference_table;
    if !types.contains_type_reference(formal) {
        return false;
    }
    let TypeReferenceNode::Named { symbol, .. } = types.type_reference(formal) else {
        return false;
    };
    matches!(
        program
            .symbols
            .builtin_type_atom(*symbol)
            .and_then(symbols::PrimitiveType::from_builtin_atom),
        Some(
            symbols::PrimitiveType::Integer(_)
                | symbols::PrimitiveType::F32
                | symbols::PrimitiveType::F64
        )
    )
}

fn fixed_nominal_head(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<SymbolHandle> {
    use crate::source_state::types::TypeReferenceNode;
    let types = &program.type_reference_table;
    if !types.contains_type_reference(reference) {
        return None;
    }
    let reference = types.unconstrained_type_reference(reference);
    let symbol = match types.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. } => *symbol,
        TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
        _ => return None,
    };
    if program
        .symbols
        .builtin_type_atom(symbol)
        .and_then(symbols::PrimitiveType::from_builtin_atom)
        .is_some()
    {
        return Some(symbol);
    }
    let data = program.data_definition_by_symbol(symbol)?;
    Some(
        data.generic_instance
            .map_or(symbol, |origin| types.type_symbol(origin)),
    )
}

fn bare_carrier_identity(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
) -> Option<crate::source_state::type_identity::NormalizedTypeIdentity> {
    while let crate::source_state::types::TypeReferenceNode::Constrained { base_type, .. } =
        program.type_reference_table.type_reference(reference)
    {
        reference = *base_type;
    }
    let inner = match program.type_reference_table.type_reference(reference) {
        crate::source_state::types::TypeReferenceNode::Reference { referee, .. } => {
            let mut stripped = *referee;
            while let crate::source_state::types::TypeReferenceNode::Constrained {
                base_type, ..
            } = program.type_reference_table.type_reference(stripped)
            {
                stripped = *base_type;
            }
            stripped
        }
        _ => reference,
    };
    let identity = program.normalized_type_identity(inner);
    identity.is_valid().then_some(identity)
}

pub(super) fn same_closed_type(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
) -> bool {
    if !program.type_reference_table.contains_type_reference(actual)
        || !program
            .type_reference_table
            .contains_type_reference(expected)
    {
        return false;
    }
    let actual = program.normalized_type_identity(actual);
    let expected = program.normalized_type_identity(expected);
    actual.is_valid() && expected.is_valid() && actual == expected
}

/// Equal normalized result-domain sets on the same path and parameter signature
/// are declaration-site duplicates (domains.md, "Result-domain overloads").
/// Fixed operator spellings retain operand-directed selection and are checked
/// by `validate_pending_token_shapes`.
pub(crate) fn reject_duplicate_result_overloads(program: &TypedTrees) -> Result<(), Diagnostic> {
    // Two machines can collide on `(source_id, module, parent, machine_callable_identity)`
    // only when they share `(source_id, module, parent, name)`. Group by that cheap key
    // first so singleton names never format or intern a callable identity.
    let machines = program.machines();
    let mut grouped = Vec::with_capacity(machines.len());
    for (ordinal, machine) in machines.iter().enumerate() {
        if !program.symbols.symbol_source_is_selected(machine.symbol)
            || machine.spelling.is_some()
            || machine.has_data_owner()
            || machine.lexical_region_origin.is_some()
            || program
                .symbols
                .get(machine.symbol)
                .declaration_owner
                .is_valid()
        {
            continue;
        }
        let source_id = program
            .symbols
            .symbol_source_span(machine.symbol)
            .map(|span| span.source_id.0);
        let module = program.symbols.symbol_module(machine.symbol);
        let parent = program.symbols.get(machine.symbol).parent;
        grouped.push((
            (
                source_id,
                (module.arena_index(), module.generation()),
                (parent.arena_index(), parent.generation()),
                machine.name.as_str(),
            ),
            ordinal,
        ));
    }
    if grouped.len() > 1 && !grouped.is_sorted() {
        grouped.sort_unstable();
    }
    let mut earliest_duplicate: Option<(
        usize,
        crate::source_state::type_identity::CallableIdentityId,
    )> = None;
    let mut seen = Vec::new();
    for bucket in grouped.chunk_by(|a, b| a.0 == b.0) {
        if bucket.len() < 2 {
            continue;
        }
        seen.clear();
        for &(_, ordinal) in bucket {
            if earliest_duplicate.is_some_and(|(first, _)| ordinal >= first) {
                break;
            }
            let machine = &machines[ordinal];
            let identity = program.machine_callable_identity(machine);
            if !identity.is_valid() {
                continue;
            }
            if seen.contains(&identity) {
                earliest_duplicate = Some((ordinal, identity));
                break;
            }
            seen.push(identity);
        }
    }
    if let Some((ordinal, identity)) = earliest_duplicate {
        let machine = &machines[ordinal];
        let dispatch = program
            .callable_result_dispatch_text(program.callable_identity_result_dispatch(identity));
        let diagnostic = Diagnostic::error(format!(
            "duplicate declaration of `{}` with the same parameter signature and normalized \
             result-domain set `{dispatch}`",
            machine.name,
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::DuplicateCallableOverload);
        return Err(match program.symbols.symbol_source_span(machine.symbol) {
            Some(span) => diagnostic.with_source_span(span),
            None => diagnostic,
        });
    }

    let mut by_name: Vec<(&str, usize)> = Vec::new();
    for trait_definition in program.traits().iter() {
        if !program
            .symbols
            .symbol_source_is_selected(trait_definition.symbol)
        {
            continue;
        }
        let requirements = program.trait_machine_signatures(trait_definition);
        if requirements.len() < 2 {
            continue;
        }
        by_name.clear();
        by_name.extend(
            requirements
                .iter()
                .enumerate()
                .filter(|(_, requirement)| requirement.spelling.is_none())
                .map(|(ordinal, requirement)| (requirement.name.as_str(), ordinal)),
        );
        if by_name.len() < 2 {
            continue;
        }
        if !by_name.is_sorted() {
            by_name.sort_unstable();
        }
        let mut earliest_req: Option<(
            usize,
            crate::source_state::type_identity::CallableIdentityId,
        )> = None;
        for bucket in by_name.chunk_by(|a, b| a.0 == b.0) {
            if bucket.len() < 2 {
                continue;
            }
            seen.clear();
            for &(_, ordinal) in bucket {
                if earliest_req.is_some_and(|(first, _)| ordinal >= first) {
                    break;
                }
                let requirement = &requirements[ordinal];
                let identity =
                    program.trait_requirement_callable_identity(trait_definition, requirement);
                if !identity.is_valid() {
                    continue;
                }
                if seen.contains(&identity) {
                    earliest_req = Some((ordinal, identity));
                    break;
                }
                seen.push(identity);
            }
        }
        if let Some((ordinal, identity)) = earliest_req {
            let requirement = &requirements[ordinal];
            let dispatch = program
                .callable_result_dispatch_text(program.callable_identity_result_dispatch(identity));
            let diagnostic = Diagnostic::error(format!(
                "duplicate requirement `{}` in trait `{}` with the same parameter signature \
                 and normalized result-domain set `{dispatch}`",
                requirement.name, trait_definition.name,
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DuplicateCallableOverload);
            return Err(
                match program.symbols.symbol_source_span(requirement.symbol) {
                    Some(span) => diagnostic.with_source_span(span),
                    None => diagnostic,
                },
            );
        }
    }
    Ok(())
}

fn owning_conformance_for_realization(
    program: &TypedTrees,
    realization_machine: SymbolHandle,
) -> Option<&crate::source_state::trait_definition::Conformance> {
    if !realization_machine.is_valid() {
        return None;
    }
    if let Some((conformance, _)) = program.owned_conformance_realization(realization_machine) {
        return Some(conformance);
    }
    if program
        .symbols
        .symbols()
        .nodes()
        .is_valid(realization_machine)
    {
        let declaration_owner = program.symbols.get(realization_machine).declaration_owner;
        if declaration_owner.is_valid()
            && let Some(conformance) = program.conformance_by_symbol(declaration_owner)
            && conformance.rows.iter().any(|row| {
                row.source.owns_realization() && row.realization_machine == realization_machine
            })
        {
            return Some(conformance);
        }
    }
    program.conformances().iter().find(|conformance| {
        conformance.rows.iter().any(|row| {
            row.source.owns_realization() && row.realization_machine == realization_machine
        })
    })
}

#[cfg(test)]
mod owning_conformance_tests {
    use super::owning_conformance_for_realization;
    use crate::source_state::{
        TypedTrees,
        name::Identifier,
        trait_definition::{Conformance, ConformanceRow, ConformanceRowSource},
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

    fn make_row(realization_machine: SymbolHandle, source: ConformanceRowSource) -> ConformanceRow {
        ConformanceRow {
            declaring_trait: SymbolHandle::invalid(),
            declaring_trait_name: Identifier::generated("Trait"),
            requirement: SymbolHandle::invalid(),
            requirement_name: Identifier::generated("req"),
            realization_machine,
            realization_state: SymbolHandle::invalid(),
            realization_name: Identifier::generated("impl_req"),
            source,
        }
    }

    #[test]
    fn owning_conformance_resolves_single_multi_row_and_fallback_owners() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            [
                (SymbolKind::Conformance, SymbolNameRef::Static("ConfDirect")),
                (SymbolKind::Conformance, SymbolNameRef::Static("ConfMulti")),
                (
                    SymbolKind::Conformance,
                    SymbolNameRef::Static("ConfFallback"),
                ),
                (SymbolKind::Machine, SymbolNameRef::Static("direct_machine")),
                (SymbolKind::Machine, SymbolNameRef::Static("multi_machine")),
                (
                    SymbolKind::Machine,
                    SymbolNameRef::Static("fallback_machine"),
                ),
                (SymbolKind::Machine, SymbolNameRef::Static("ref_machine")),
            ],
        );
        let conf_direct = children.handle_at(0);
        let conf_multi = children.handle_at(1);
        let conf_fallback = children.handle_at(2);
        let direct_machine = children.handle_at(3);
        let multi_machine = children.handle_at(4);
        let fallback_machine = children.handle_at(5);
        let ref_machine = children.handle_at(6);
        let mut symbols = builder.finish();
        symbols
            .record_declaration_owner(direct_machine, conf_direct)
            .unwrap();
        symbols
            .record_declaration_owner(multi_machine, conf_multi)
            .unwrap();
        let mut program = TypedTrees::with_roots(Default::default(), Default::default(), symbols);

        program.push_conformance(Conformance {
            symbol: conf_direct,
            rows: vec![
                make_row(ref_machine, ConformanceRowSource::Reference),
                make_row(direct_machine, ConformanceRowSource::Inline),
            ],
            ..Default::default()
        });
        program.push_conformance(Conformance {
            symbol: conf_multi,
            rows: vec![
                make_row(multi_machine, ConformanceRowSource::Inline),
                make_row(multi_machine, ConformanceRowSource::TraitDefault),
            ],
            ..Default::default()
        });
        program.push_conformance(Conformance {
            symbol: conf_fallback,
            rows: vec![make_row(
                fallback_machine,
                ConformanceRowSource::Synthesized,
            )],
            ..Default::default()
        });

        assert_eq!(
            owning_conformance_for_realization(&program, direct_machine).map(|c| c.symbol),
            Some(conf_direct)
        );
        assert_eq!(
            owning_conformance_for_realization(&program, multi_machine).map(|c| c.symbol),
            Some(conf_multi)
        );
        assert_eq!(
            owning_conformance_for_realization(&program, fallback_machine).map(|c| c.symbol),
            Some(conf_fallback)
        );
        assert_eq!(
            owning_conformance_for_realization(&program, ref_machine).map(|c| c.symbol),
            None
        );
    }
}
