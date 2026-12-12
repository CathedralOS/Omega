//! Construct a typed caller containing the actual source call. Its selected
//! declaration and materialized arguments go through ordinary call checking.

use super::super::typed_invocation::TypedInvocationDeclaration;
use super::arguments;
use crate::compile_time_invocations::BuildTimeValue;
use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::CallableDeclaration;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
};
use crate::source_state::machine::Machine;
use crate::source_state::name::Identifier;
use crate::source_state::references::{StaticArgumentCall, StaticArgumentRole};
use crate::source_state::reflection::construction::declaration_query_argument_role;
use crate::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

/// One generated caller in a probe program, and the call it returns.
#[derive(Debug, Clone)]
pub(super) struct TypedCall {
    pub(super) caller: SymbolHandle,
    pub(super) schema_type: Option<TypeReferenceHandle>,
    pub(super) call: ExpressionHandle,
    /// Actual backing and issued opaque inputs of the checked probe. Constructed
    /// source values retain their ordinary literal premises.
    pub(super) input_values: Vec<BuildTimeValue>,
}

/// Adds to `probe` a new caller that returns `request` with `arguments`.
/// `program` is the source `probe` was copied from: every authored row is
/// read there, so callers added to the same probe earlier cannot change what
/// this one reads. A failure can leave part of a caller in `probe`.
pub(super) fn prepare_into(
    program: &TypedTrees,
    probe: &mut TypedTrees,
    requester: SymbolHandle,
    declaration: CallableDeclaration<'_>,
    request: &TableCallExpression,
    arguments: &[BuildTimeValue],
    request_expression: ExpressionHandle,
    selected: Option<(&StaticMachineArgument, SymbolHandle)>,
    shared_schema: bool,
) -> Result<TypedCall, String> {
    if request.authored_machine_application.is_valid()
        && !program
            .expression_table
            .static_machine_application_is_valid(request.authored_machine_application)
    {
        return Err("source invocation has no retained static application".into());
    }
    let source_span = if request_expression.is_valid() {
        if !program
            .expression_table
            .expression_is_valid(request_expression)
            || program.expression_table.call_node(request_expression) != Some(request)
        {
            return Err(
                "internal compiler error: invocation call does not match its saved source location"
                    .into(),
            );
        }
        program.expression_table.try_source_span(request_expression)
    } else {
        None
    };
    // Allocate this call's real source owner before closing the selected
    // application. Its result below comes from that public signature before
    // the caller enters typed preparation or judgment.
    let original_result = declaration.shape(program)?.return_type;
    // Layout schemas are compiler-supplied data. Other invocations retain
    // their literal expressions as premises for value-dependent calls.
    let layout_schema = selected.is_some()
        && matches!(declaration,
            CallableDeclaration::Signature(signature) if {
                let template = program.closed_requirement_application(signature.symbol)
                    .map_or(signature.symbol, |application| application.template);
                program.core_vocabulary(template) == Some(language_core::core_vocabulary::CoreVocabulary::FixedLayoutPlan)
            }
        );
    let caller = TypedInvocationDeclaration::new(probe, requester, "@const-invocation");
    let mut call = request.clone();
    if request_expression.is_valid() && matches!(declaration, CallableDeclaration::Signature(_)) {
        // This is another actual call of the same public requirement. Its
        // application belongs to this caller, while the original source row
        // and every supplied operand keep their existing owner and identity.
        let (_, captures, application) = probe.expression_table.copy_call_operands_from(
            &program.expression_table,
            &[],
            request.authored_machine_application,
        );
        if !captures.is_empty() || !application.is_valid() {
            return Err("copied public call has no complete source application".into());
        }
        probe
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = caller.symbol;
        call.authored_machine_application = application;
    }
    let concrete = probe
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call.clone())));
    let selected_signature = if let Some((selection, selection_owner)) = selected {
        if request_expression.is_valid() || request.receiver.is_valid() {
            return Err(
                "internal compiler error: selected invocation cannot replace a declared receiver"
                    .into(),
            );
        }
        if !program.symbols.symbols().nodes().is_valid(selection_owner) {
            return Err("selected invocation lost its supplying declaration".into());
        }
        let mut selection = probe
            .expression_table
            .copy_static_argument_from_self(selection);
        let name = Identifier::from(probe.symbols.name(selection.symbol));
        if selection.path.is_empty() {
            // The resolved declaration supplies diagnostic text only; its
            // symbol and complete source operand remain the selected identity.
            selection.path = vec![name.clone()].into_boxed_slice();
        }
        let application = if selection.type_reference.is_valid() {
            selection.type_reference
        } else {
            probe.static_operand_type_reference_in_scope(&selection, selection_owner)?
        };
        selection.type_reference = application;
        let supplier = probe.static_operand_region_supplier(&selection, selection_owner)?;
        call.requirement_application = application;
        let mut path = arguments::name_path(probe, selection.symbol, name);
        path.static_application = probe.expression_table.insert_static_member(selection);
        call.receiver = probe.expression_table.insert(ExpressionNode::Name(path));
        *probe.expression_table.expression_mut(concrete) = ExpressionNode::Call(Box::new(call));
        // The retained selection and its applied signature keep the original
        // supplier. The call application's owner is the generated machine.
        probe.retain_call_static_argument_context(concrete, caller.symbol)?;
        call = probe
            .expression_table
            .call_node(concrete)
            .cloned()
            .ok_or("selected invocation lost its retained source call")?;
        probe.prepare_applied_callable_signatures_for_application(supplier, application)?;
        Some(
            probe
                .named_conformance_call_member(&call)?
                .ok_or("selected invocation has no exact public requirement row")?
                .2
                .clone(),
        )
    } else {
        None
    };
    let declaration = selected_signature
        .as_ref()
        .map_or(declaration, CallableDeclaration::Signature);
    let shape = declaration.shape(probe)?;
    let parameters = shape.parameters.to_vec();
    let declared_result = shape.return_type;
    let (type_param_symbols, has_non_type_static_param) = {
        let static_params = declaration.static_parameters(probe)?;
        let mut symbols = Vec::with_capacity(static_params.len());
        let mut non_type = false;
        for parameter in static_params {
            if !matches!(parameter.kind, TypeParameterKind::Type) {
                non_type = true;
            }
            symbols.push(parameter.symbol);
        }
        (symbols, non_type)
    };
    // These are fresh caller binders, not the callee's region identities.
    // Ordinary call checking relates them through the actual formal inputs.
    let lifetime_parameters = declaration.lifetime_parameters(probe)?.to_vec();
    // Region substitution resolves declaration ordinals through the canonical
    // machine table, including inside nominal applications. Publish this
    // caller's telescope before constructing any such types.
    let mut body = caller.define(probe, original_result, lifetime_parameters);
    let declaration_argument = declaration_query_argument_role(
        program,
        StaticArgumentCall::Expression(ExpressionHandle::invalid(), request),
    ) == StaticArgumentRole::DeclarationDescription;
    if declaration_argument {
        if !arguments.is_empty()
            || program
                .expression_table
                .expression_handles(request.arguments)
                .len()
                != parameters.len()
        {
            return Err(
                "internal compiler error: declaration query requires its source operand, not a runtime argument".into(),
            );
        }
    } else if parameters.len() != arguments.len() {
        return Err("constant invocation arguments differ from its checked entry arity".into());
    }
    let static_call = StaticArgumentCall::Expression(request_expression, request);
    let original_supplied = static_call.arguments(program);
    if !request.machine_arguments.is_empty()
        && request.machine_arguments.as_ref() != original_supplied
    {
        return Err(
            "internal compiler error: invocation static arguments do not match their saved application".into(),
        );
    }
    if has_non_type_static_param {
        return Err("internal compiler error: non-type static arguments are not evaluated".into());
    }
    if type_param_symbols.len() != original_supplied.len() {
        return Err("source invocation lost its complete static argument list".into());
    }
    let owner = static_call.lexical_owner(program);
    if !original_supplied.is_empty() && !program.symbols.symbols().nodes().is_valid(owner) {
        return Err("source invocation static arguments lost their supplying declaration".into());
    }
    let mut substitutions = Vec::with_capacity(type_param_symbols.len());
    let mut materialized_supplied: Option<Vec<StaticMachineArgument>> = None;
    for (index, (&param_symbol, original_arg)) in
        type_param_symbols.iter().zip(original_supplied).enumerate()
    {
        let resolved_ref = if original_arg.type_reference.is_valid() {
            // A stale supplied reference is malformed, not a missing operand
            // that can be rebuilt from its remaining symbol or spelling.
            if !program
                .type_reference_table
                .contains_type_reference(original_arg.type_reference)
            {
                return Err("source invocation type argument has no retained reference".into());
            }
            original_arg.type_reference
        } else {
            // A bare type retains its declaration and full static application.
            // Form its reference through that same owner before substitution;
            // applied type expressions already have their retained reference.
            let supplied = materialized_supplied.get_or_insert_with(|| original_supplied.to_vec());
            let argument = &mut supplied[index];
            let materialized_ref = probe
                .static_operand_type_reference_in_scope(argument, owner)
                .map_err(|reason| format!("source invocation type argument: {reason}"))?;
            argument.type_reference = materialized_ref;
            materialized_ref
        };
        substitutions.push((param_symbol, resolved_ref));
    }
    if !substitutions.is_empty() {
        if substitutions.len() <= 8 {
            let mut refs = [TypeReferenceHandle::invalid(); 8];
            for (slot, (_, reference)) in refs.iter_mut().zip(&substitutions) {
                *slot = *reference;
            }
            probe
                .require_owned_application_operands(&refs[..substitutions.len()], owner)
                .map_err(|reason| format!("source invocation type argument ownership: {reason}"))?;
        } else {
            let references = substitutions
                .iter()
                .map(|(_, reference)| *reference)
                .collect::<Vec<_>>();
            probe
                .require_owned_application_operands(&references, owner)
                .map_err(|reason| format!("source invocation type argument ownership: {reason}"))?;
        }
    }
    if let Some(supplied) = materialized_supplied.as_ref() {
        let application = call.authored_machine_application;
        if application.is_valid() {
            let retained = probe
                .expression_table
                .static_machine_application_arguments_mut(application);
            if retained.len() != supplied.len() {
                return Err("source invocation static application lost its argument span".into());
            }
            retained.clone_from_slice(supplied);
        }
        if request_expression.is_valid()
            && !request.machine_arguments.is_empty()
            && call.authored_machine_application == request.authored_machine_application
        {
            let ExpressionNode::Call(original) =
                probe.expression_table.expression_mut(request_expression)
            else {
                return Err(
                    "source invocation lost its original call during operand preparation".into(),
                );
            };
            original.machine_arguments = supplied.clone().into_boxed_slice();
        }
    }
    let first_type = probe.type_reference_table.type_reference_count();
    let (input_types, result_type) = if parameters.len() <= 8 {
        let mut param_refs = [TypeReferenceHandle::invalid(); 8];
        for (slot, parameter) in param_refs.iter_mut().zip(&parameters) {
            *slot = parameter.type_reference;
        }
        probe.instantiate_invocation_signature(
            &param_refs[..parameters.len()],
            declared_result,
            &substitutions,
            declaration,
            &mut body.machine,
        )?
    } else {
        let param_refs = parameters
            .iter()
            .map(|parameter| parameter.type_reference)
            .collect::<Vec<_>>();
        probe.instantiate_invocation_signature(
            &param_refs,
            declared_result,
            &substitutions,
            declaration,
            &mut body.machine,
        )?
    };
    typed_trees::data_applications::prepare_from(probe, first_type)?;
    // The caller returns the request's instantiated result. An applied
    // generic data result is read through its application row even when
    // signature instantiation reused an existing handle.
    if result_type.is_valid() && probe.data_application_definition(result_type).is_none() {
        typed_trees::data_applications::prepare(probe, result_type)?;
    }
    body.state.return_type = result_type;
    let materialize_types = probe.type_reference_table.type_reference_count();
    let actuals = arguments::materialize(
        probe,
        &mut body.state,
        &parameters,
        arguments,
        &input_types,
        layout_schema,
        shared_schema,
    )?;
    typed_trees::data_applications::prepare_from(probe, materialize_types)?;
    if let Some(supplied) = materialized_supplied
        && !call.machine_arguments.is_empty()
    {
        call.machine_arguments = supplied.into_boxed_slice();
    }
    if !declaration_argument {
        call.arguments = probe
            .expression_table
            .insert_expression_handles(actuals.expressions);
    }
    *probe.expression_table.expression_mut(concrete) = ExpressionNode::Call(Box::new(call));
    let call_span = source_span
        .or_else(|| probe.symbols.symbol_provenance_source_span(requester))
        .ok_or("source invocation lost its actual requesting source")?;
    probe.expression_table.set_source_span(concrete, call_span);
    let owner = body.return_expression(probe, concrete)?;
    probe.retain_call_static_argument_context(concrete, owner)?;
    Ok(TypedCall {
        caller: owner,
        schema_type: actuals.schema_type,
        call: concrete,
        input_values: actuals.input_values,
    })
}

pub(super) fn direct_call(
    program: &TypedTrees,
    machine: &Machine,
) -> Result<TableCallExpression, String> {
    let [entry] = program
        .machine_states(machine)
        .as_array()
        .ok_or("constant invocation has no exact entry state")?;
    Ok(declaration_call(entry.symbol, entry.name.clone()))
}

pub(super) fn declaration_call(target: SymbolHandle, name: Identifier) -> TableCallExpression {
    TableCallExpression {
        authored_operator: None,
        // The retained declaration is the callee; there is no runtime value.
        runtime_call: None,
        authored_call_selection: None,
        authored_call_binding: None,
        authored_machine_application: Default::default(),
        requirement_application: Default::default(),
        exact_coercion_target: TypeReferenceHandle::invalid(),
        receiver: ExpressionHandle::invalid(),
        target_symbol: target,
        static_machine_parameter: SymbolHandle::invalid(),
        callback_result_relation: SymbolHandle::invalid(),
        target: name,
        static_requirement_dispatch: None,
        machine_arguments: Box::default(),
        quotient_operation: None,
        private_layout_operation: None,
        installed_interrupt_operation: None,
        layout_query: None,
        native_code_layout: None,
        build_selection: Default::default(),
        arguments: Default::default(),
        evidence_arguments: Box::default(),
        operational_acknowledgement: language_core::CallOperationalAcknowledgement::default(),
    }
}
