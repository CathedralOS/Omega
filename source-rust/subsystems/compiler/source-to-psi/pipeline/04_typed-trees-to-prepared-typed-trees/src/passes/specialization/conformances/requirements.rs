//! Requirement-application binding, callable-parameter binding, and implementation selections.

use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::{StaticRequirementDispatch, TypedTrees};
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::{self, Operand, Served, Stop, bind, unserved};

use super::sites::{Applied, Site};

/// Bind a call through a generic callable parameter (`V::<u32>(a)`) to the
/// parameter's own signature binders so the generic check form reads the
/// exact applied signature and rejects arity or bound mismatches up front.
pub(super) fn bind_callable_parameter(
    program: &mut TypedTrees,
    applied: &Applied,
    declaration: SymbolHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    arguments: &[StaticMachineArgument],
) -> Served<()> {
    if parameters.len() != arguments.len() {
        return Err(Stop::Rejected(format!(
            "call to `{}` requires {} static argument(s) and received {}",
            program.symbols.name(applied.target),
            parameters.len(),
            arguments.len(),
        )));
    }
    if parameters.is_empty() {
        return Ok(());
    }
    if !parameters.iter().all(|parameter| {
        matches!(
            parameter.kind,
            TypeParameterKind::Type
                | TypeParameterKind::Const { .. }
                | TypeParameterKind::Value { .. }
                | TypeParameterKind::Machine { .. }
        )
    }) {
        return Ok(());
    }
    let supplying_owner = program
        .expression_table
        .static_machine_application(applied.application)
        .lexical_owner;
    let mut operands = Vec::with_capacity(parameters.len());
    for (parameter, argument) in parameters.iter().zip(arguments) {
        operands.push(Operand::read_after(
            program,
            parameter,
            argument,
            supplying_owner,
            &operands,
        )?);
    }
    program
        .expression_table
        .static_machine_application_mut(applied.application)
        .binding_declaration = declaration;
    bind(program, applied.application, &operands)?;
    Ok(())
}

/// A call through an implementation parameter to a requirement that takes
/// value parameters, `Implementation::value::<7>(7)`: nothing is generated for
/// it, because the machine it enters is known only once the implementation
/// is. Its arguments are bound to the requirement's parameters, so the
/// requirement's contract can be read at them, and the call is served as an
/// application when a generated machine points it at a realizing machine.
/// A requirement with any other kind of parameter is left as typing wrote
/// it.
pub(super) fn bind_requirement(
    program: &mut TypedTrees,
    applied: &Applied,
    arguments: &[StaticMachineArgument],
) -> Served<()> {
    let Ok(Some(requirement)) = program.evidence_requirement_declaration(applied.target) else {
        return Ok(());
    };
    let declaration = requirement.symbol;
    let parameters = program
        .data_type_parameters
        .span_or_empty(requirement.type_parameters)
        .iter()
        .cloned()
        .collect::<Vec<_>>();
    if !parameters.iter().all(|parameter| {
        matches!(
            parameter.kind,
            crate::source_state::data::TypeParameterKind::Const { .. }
                | crate::source_state::data::TypeParameterKind::Value { .. }
        )
    }) {
        return Ok(());
    }
    if parameters.len() != arguments.len() {
        return Err(unserved(
            "a requirement call needs one argument for each declared binder",
        ));
    }
    let supplying_owner = program
        .expression_table
        .static_machine_application(applied.application)
        .lexical_owner;
    let mut operands = Vec::with_capacity(parameters.len());
    for (parameter, argument) in parameters.iter().zip(arguments) {
        operands.push(Operand::read(
            program,
            parameter,
            argument,
            supplying_owner,
        )?);
    }
    program
        .expression_table
        .static_machine_application_mut(applied.application)
        .binding_declaration = declaration;
    bind(program, applied.application, &operands)?;
    Ok(())
}

/// A call that names a trait's requirement and applies the requirement's own
/// parameters, `Probe::take::<Reading>(reading)`. A requirement has no body to
/// copy, so what the application selects is the requirement's signature and
/// contract with each parameter replaced: one closed requirement per
/// application, which the call then names. generics.md, "Closed applications
/// and canonical identity": two calls at the same arguments name the same
/// closed requirement (`TypedTrees::instantiate_requirement_application`
/// keys it by the application's identity).
///
/// An explicit trait application or a named implementation supplies the
/// declaring trait's arguments. Requirements of a trait with no parameters
/// can use its declared scope. Each supplied operand is read by [`Operand::read`].
pub(super) fn apply_requirement(
    program: &mut TypedTrees,
    site: Site,
    applied: &Applied,
    arguments: &mut [StaticMachineArgument],
    generated: &mut super::GeneratedMachines,
) -> Served<()> {
    if let Some(parameter) = selected_implementation_parameter(program, applied, arguments) {
        // `Issuer::issue::<I>(value)` names the requirement and the provider
        // parameter that implements it: the same call as `I::issue(value)`.
        // Specialization closes `I` at each provider, as it closes that form.
        if let Some(call) = site.static_fields_mut(program) {
            *call.arguments = Box::new([]);
        }
        match site {
            Site::Expression(handle) => {
                let receiver = match program.expression_table.expression(handle) {
                    crate::source_state::expression::ExpressionNode::Call(call) => call.receiver,
                    _ => crate::source_state::expression::ExpressionHandle::invalid(),
                };
                if receiver.is_valid()
                    && let crate::source_state::expression::ExpressionNode::Name(path) =
                        program.expression_table.expression_mut(receiver)
                {
                    path.symbol = parameter;
                }
            }
            Site::Statement(handle) => {
                if let crate::source_state::statement::StatementNode::Call(call) =
                    program.statement_table.statement_mut(handle)
                {
                    call.receiver_symbol = parameter;
                }
            }
            Site::MachineValue(_) => {}
        }
        program
            .expression_table
            .set_static_machine_application_arguments(applied.application, &[]);
        return Ok(());
    }
    if let Some((owner, requirement)) = program.trait_machine_signature(applied.target)
        && !owner.is_boundary
        && owner.type_parameters.is_empty()
        && owner.lifetime_parameters.is_empty()
        && requirement.type_parameters.is_empty()
        && requirement.lifetime_parameters.is_empty()
        && let [selected] = arguments
        && selected.application.is_none()
        && selected.const_literal.is_none()
        && let Some(selected_symbol) = (if selected.symbol.is_valid() {
            Some(selected.symbol)
        } else if selected.type_reference.is_valid() {
            match program
                .type_reference_table
                .type_reference(selected.type_reference)
            {
                crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                    symbol.is_valid().then_some(*symbol)
                }
                _ => None,
            }
        } else {
            None
        })
        && let Some(conformance) = program.conformance_by_symbol(selected_symbol)
    {
        let owner_symbol = owner.symbol;
        let conformance_symbol = conformance.symbol;
        let conformance_trait_symbol = conformance.trait_symbol;
        let conforms = crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
            program,
            conformance,
        )
        .and_then(|scope| scope.declaring_scope(program, owner_symbol))
        .is_some();
        if !conforms {
            let impl_name = program.symbols.name(conformance_symbol);
            let actual_trait = program.symbols.name(conformance_trait_symbol);
            let expected_trait = program.symbols.name(owner_symbol);
            return Err(Stop::Rejected(format!(
                "`{impl_name}` implements `{actual_trait}<>`, which neither is nor inherits `{expected_trait}`"
            )));
        }
        let mut rows = conformance
            .rows
            .iter()
            .filter(|row| row.requirement == applied.target);
        let (Some(row), None) = (rows.next(), rows.next()) else {
            return Err(unserved(
                "selected implementation needs exactly one row for the called requirement",
            ));
        };
        if !row.realization_machine.is_valid() || !row.realization_state.is_valid() {
            return Err(unserved(
                "selected implementation row has no realization machine or state",
            ));
        }
        if let Some(call) = site.static_fields_mut(program) {
            *call.arguments = Box::new([]);
        }
        match site {
            Site::Expression(handle) => {
                let receiver = match program.expression_table.expression(handle) {
                    crate::source_state::expression::ExpressionNode::Call(call) => call.receiver,
                    _ => crate::source_state::expression::ExpressionHandle::invalid(),
                };
                if receiver.is_valid()
                    && let crate::source_state::expression::ExpressionNode::Name(path) =
                        program.expression_table.expression_mut(receiver)
                {
                    path.symbol = conformance_symbol;
                }
            }
            Site::Statement(handle) => {
                if let crate::source_state::statement::StatementNode::Call(call) =
                    program.statement_table.statement_mut(handle)
                {
                    call.receiver_symbol = conformance_symbol;
                }
            }
            Site::MachineValue(_) => {}
        }
        program
            .expression_table
            .set_static_machine_application_arguments(applied.application, &[]);
        return Ok(());
    }
    let reference = site.requirement_application(program);
    let receiver = match site.call(program) {
        Some(StaticArgumentCall::Expression(_, call)) => program
            .expression_table
            .name_path_node(call.receiver)
            .map(|name| name.symbol),
        Some(StaticArgumentCall::Statement(call)) => Some(call.receiver_symbol),
        None => None,
    };
    let lexical_owner = program
        .expression_table
        .static_machine_application(applied.application)
        .lexical_owner;
    let environment = if reference.is_valid() {
        let (owner, _) = program
            .trait_machine_signature(applied.target)
            .ok_or(unserved("applied requirement lost its declaration"))?;
        let receiver = program
            .applied_requirement_scope(lexical_owner, reference)
            .ok_or(unserved("requirement call lost its applied trait scope"))?;
        Some(
            receiver
                .declaring_scope(program, owner.symbol)
                .ok_or(unserved(
                    "requirement call has no unique declaring trait application",
                ))?
                .environment(),
        )
    } else if let Some(receiver) = receiver
        && let Some(member) = program
            .static_record_bound_requirement(lexical_owner, receiver, applied.target)
            .map_err(|_| unserved("static record call lost its declared requirement application"))?
    {
        Some(member.application.environment())
    } else if program
        .trait_machine_signature(applied.target)
        .is_some_and(|(owner, _)| {
            !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
        })
    {
        // A named, closed implementation supplies its trait arguments
        // even when the call does not write a type application.
        let receiver_symbol = match site.call(program) {
            Some(StaticArgumentCall::Expression(_, call)) => program
                .expression_table
                .name_path_node(call.receiver)
                .map(|path| path.symbol),
            Some(StaticArgumentCall::Statement(call))
                if call.static_requirement_dispatch.is_none() =>
            {
                Some(call.receiver_symbol)
            }
            _ => None,
        };
        let resolved_receiver = receiver_symbol.map(|symbol| {
            if program.const_declaration_by_symbol(symbol).is_some()
                && let Ok(selected) = program.named_record_selection(symbol)
            {
                match selected.target {
                    crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                        conformance,
                    ) => conformance,
                    crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                        slot,
                        ..
                    } => slot,
                }
            } else {
                symbol
            }
        });
        if let Some(slot) = resolved_receiver
            .and_then(|symbol| program.trait_definition_by_symbol(symbol))
            .filter(|declaration| declaration.is_boundary && declaration.type_parameters.is_empty())
        {
            let owner = program
                .trait_machine_signature(applied.target)
                .map(|(owner, _)| owner.symbol)
                .ok_or(unserved("boundary slot call lost its declaring trait"))?;
            Some(
                crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot)
                    .declaring_scope(program, owner)
                    .map(|scope| scope.environment())
                    .ok_or(unserved(
                        "boundary slot call lost its inherited declaring trait application",
                    ))?,
            )
        } else {
            let requirement_application = match site.call(program) {
                Some(StaticArgumentCall::Expression(_, call)) => call.requirement_application,
                _ => crate::source_state::types::TypeReferenceHandle::invalid(),
            };
            let member = match site.call(program) {
                Some(StaticArgumentCall::Expression(_, call)) => {
                    program.named_conformance_call_member(call)
                }
                Some(StaticArgumentCall::Statement(call))
                    if call.static_requirement_dispatch.is_none() =>
                {
                    program.named_conformance_member(
                        resolved_receiver.unwrap_or(call.receiver_symbol),
                        applied.target,
                    )
                }
                _ => Ok(None),
            }
            .map_err(unserved)?;
            member
                .map(|(conformance, row, _)| {
                    let scope = if requirement_application.is_valid() {
                        crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                            program,
                            requirement_application,
                            lexical_owner,
                        )
                    } else {
                        crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                            program,
                            conformance,
                        )
                    };
                    scope
                        .and_then(|scope| scope.declaring_scope(program, row.declaring_trait))
                        .map(|scope| scope.environment())
                        .ok_or(unserved(
                            "selected requirement lost its declaring trait application",
                        ))
                })
                .transpose()?
        }
    } else {
        None
    };
    let parameters = program
        .trait_machine_signature(applied.target)
        .map(|(_, requirement)| {
            program
                .state_signature_type_parameters(requirement)
                .to_vec()
        })
        .unwrap_or_default();
    let mut changed = super::applied_conformances::close_static_arguments(
        program,
        arguments,
        lexical_owner,
        generated,
    )?;
    if parameters.len() == arguments.len() {
        for (parameter, argument) in parameters.iter().zip(arguments.iter_mut()) {
            let closes = match parameter.kind {
                TypeParameterKind::Machine { .. } => true,
                TypeParameterKind::Proof { .. } => {
                    argument.const_literal.is_none() && argument.evidence_projection.is_none()
                }
                _ => false,
            };
            if closes && argument.application.is_some() {
                super::application::close_machine_argument(
                    program,
                    applied.application,
                    argument,
                    generated,
                )?;
                changed = true;
            }
        }
    }
    if changed {
        program
            .expression_table
            .set_static_machine_application_arguments(applied.application, arguments);
        if let Some(call) = site.static_fields_mut(program) {
            *call.arguments = arguments.to_vec().into_boxed_slice();
        }
    }
    let selected = if let Some(environment) = environment {
        static_operand_binding::prepare_requirement_in_scope(
            program,
            &environment,
            applied.target,
            applied.application,
            arguments,
        )?
    } else {
        static_operand_binding::prepare_requirement_application(
            program,
            applied.target,
            applied.application,
            arguments,
        )?
    };
    if let Some(closed) = selected {
        // A runtime-capable value binder keeps ordinary argument semantics
        // (build/provider_selection.md): the closed requirement takes it as a
        // leading formal, and the call passes the value it named.
        let runtime_subjects = program
            .expression_table
            .static_machine_application_bindings(applied.application)
            .iter()
            .filter_map(|binding| match binding.value {
                StaticMachineBindingValue::RuntimeValue { subject, .. } => Some(subject),
                _ => None,
            })
            .collect::<Vec<_>>();
        site.enter_with_runtime_arguments(program, closed, &runtime_subjects);
    }
    Ok(())
}

/// One requirement of an implementation parameter as a generated machine
/// calls it: the symbol a call through the parameter targets in the generic
/// body, and the selected operation that call enters instead.
pub(super) struct Selection {
    pub(super) placeholder: SymbolHandle,
    pub(super) dispatch: StaticRequirementDispatch,
}

/// The operation each implementation operand selects for every requirement
/// its parameter offers. A requirement the implementation gives no row for,
/// or one with parameters of its own other than value parameters, leaves the
/// application unserved.
pub(super) fn selections(program: &TypedTrees, operands: &[Operand]) -> Served<Vec<Selection>> {
    let mut selected = Vec::new();
    for operand in operands {
        if !matches!(operand.value, StaticMachineBindingValue::Conformance(_)) {
            continue;
        }
        let Some(implementation) = operand
            .declaration()
            .and_then(|declaration| program.conformance_by_symbol(declaration))
        else {
            return Err(unserved(
                "a selected implementation operand has no conformance declaration",
            ));
        };
        let placeholders = program
            .symbols
            .child_handles(operand.parameter)
            .ok_or(unserved(
                "an implementation binder has no requirement placeholders",
            ))?;
        for placeholder in placeholders {
            let Some(requirement) = program
                .evidence_requirement_declaration(placeholder)
                .map_err(unserved)?
            else {
                return Err(unserved(
                    "an implementation placeholder has no exact requirement declaration",
                ));
            };
            // A requirement's own value parameters are bound at each call
            // through it (`bind_requirement`); any other parameter of its
            // own is not carried.
            let only_values = program
                .data_type_parameters
                .span_or_empty(requirement.type_parameters)
                .iter()
                .all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    )
                });
            if !only_values
                || !requirement.lifetime_parameters.is_empty()
                || !requirement.conformance_bounds.is_empty()
            {
                return Err(unserved(
                    "an implementation requirement needs only value parameters without lifetimes or conformance bounds",
                ));
            }
            let mut rows = implementation
                .rows
                .iter()
                .filter(|row| row.requirement == requirement.symbol);
            let (Some(row), None) = (rows.next(), rows.next()) else {
                return Err(unserved(
                    "an implementation needs exactly one row for each selected requirement",
                ));
            };
            if !row.realization_machine.is_valid() || !row.realization_state.is_valid() {
                return Err(unserved(
                    "a selected implementation row has no realization machine or state",
                ));
            }
            selected.push(Selection {
                placeholder,
                dispatch: StaticRequirementDispatch {
                    evidence_parameter: operand.parameter,
                    declaring_trait: row.declaring_trait,
                    requirement: row.requirement,
                    realization_machine: row.realization_machine,
                    realization_state: row.realization_state,
                },
            });
        }
    }
    Ok(selected)
}

/// The one argument of a call to a requirement of a trait with no parameters
/// that names a static parameter declared as an implementation of that trait
/// (`const I: Issuer`).
fn selected_implementation_parameter(
    program: &TypedTrees,
    applied: &Applied,
    arguments: &[StaticMachineArgument],
) -> Option<SymbolHandle> {
    let (owner, requirement) = program.trait_machine_signature(applied.target)?;
    if !owner.type_parameters.is_empty()
        || !owner.lifetime_parameters.is_empty()
        || !requirement.type_parameters.is_empty()
        || !requirement.lifetime_parameters.is_empty()
    {
        return None;
    }
    let [selected] = arguments else {
        return None;
    };
    if selected.application.is_some()
        || selected.const_literal.is_some()
        || selected.evidence_projection.is_some()
    {
        return None;
    }
    let symbol = match program
        .type_reference_table
        .type_reference(selected.type_reference)
    {
        crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => *symbol,
        _ => selected.symbol,
    };
    if !symbol.is_valid() {
        return None;
    }
    let parent = program.symbols.get(symbol).parent;
    let parameter = program
        .declaration_type_parameters(parent)
        .iter()
        .find(|parameter| parameter.symbol == symbol)?
        .clone();
    let TypeParameterKind::Const { type_reference } = parameter.kind else {
        return None;
    };
    matches!(
        program.type_reference_table.type_reference(type_reference),
        crate::source_state::types::TypeReferenceNode::Named { symbol: declared, .. }
            if *declared == owner.symbol
    )
    .then_some(symbol)
}
