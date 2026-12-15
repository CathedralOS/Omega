//! Call-site dispatch, static application closing, and copied-nested receipts.

use crate::source_state::TypedTrees;
use crate::source_state::data::{TypeParameter, TypeParameterKind};
use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::references::StaticArgumentRole;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::{Operand, Served, Stop, bind, unserved};

use super::copy::generate;
use super::installed_interrupts;
use super::requirements::{apply_requirement, bind_callable_parameter, bind_requirement};
use super::sites::{Applied, Site, entered_machine};
use super::{GeneratedMachines, symbol_order};

#[inline]
fn machine_has_callable_parameters(machine: &crate::source_state::machine::Machine) -> bool {
    !machine.type_parameters.is_empty() || !machine.conformance_bounds.is_empty()
}

pub(super) fn specializes_sealed_header(program: &TypedTrees, declaration: SymbolHandle) -> bool {
    program
        .sealed_callable(declaration)
        .is_some_and(|intrinsic| {
            intrinsic.specializes_bodyless_header()
                || (matches!(
                    intrinsic,
                    language_core::sealed_intrinsics::SealedIntrinsic::PlacementLifecycle {
                        content: language_core::sealed_intrinsics::PlacementContent::Resident
                            | language_core::sealed_intrinsics::PlacementContent::Run,
                        ..
                    }
                ) && program.access_borrow_factory(declaration).is_none())
        })
}

pub(super) fn serve(
    program: &mut TypedTrees,
    site: Site,
    generated: &mut GeneratedMachines,
    index: &mut super::SpecializationIndex,
) -> Served<()> {
    if let Site::MachineValue(expression) = site {
        let before = program.machines().len();
        let handled =
            super::finite_families::specialize_machine_value(program, expression, generated)?;
        if program.machines().len() != before {
            index.mark_closed_requirements_dirty();
        }
        if handled {
            return Ok(());
        }
    }
    let Some(applied) = site.applied(program) else {
        return Ok(());
    };
    if applied.selected_otherwise {
        return Ok(());
    }
    if !applied.application.is_valid() {
        if index.is_static_machine_contract(program, applied.target)
            && let Some(contract) = program.retained_static_machine_contract(applied.target)
        {
            let parameters = program.state_signature_type_parameters(contract.signature());
            if !parameters.is_empty() {
                return Err(Stop::Rejected(format!(
                    "call to `{}` requires {} static argument(s) and received 0",
                    program.symbols.name(applied.target),
                    parameters.len(),
                )));
            }
        }
        return Ok(());
    }
    if index.is_closed_requirement(program, applied.target)
        && program
            .closed_requirement_application(applied.target)
            .is_some()
    {
        program
            .require_closed_requirement_call_application(applied.target, applied.application)
            .map_err(unserved)?;
        let reference = site.requirement_application(program);
        if reference.is_valid() {
            let owner = program
                .expression_table
                .static_machine_application(applied.application)
                .lexical_owner;
            let scope = program
                .applied_requirement_scope(owner, reference)
                .ok_or(unserved(
                    "closed requirement call lost its trait application",
                ))?;
            if !program.requirement_application_matches_contract_scope(applied.target, &scope) {
                return Err(unserved(
                    "closed requirement call changed its trait application",
                ));
            }
        }
        return Ok(());
    }
    let entered = entered_machine(program, applied.target);
    if let Some((declaration, _)) = entered
        && index.is_bodyless_machine(program, declaration)
        && program
            .preparable_bodyless_declaration(applied.target)
            .map_err(unserved)?
            .is_some()
    {
        installed_interrupts::prepare_registrar(program, site, &applied)?;
        if !specializes_sealed_header(program, declaration) {
            program
                .prepare_bodyless_callable_application(applied.application, applied.target)
                .map_err(unserved)?;
            return Ok(());
        }
    }
    if index.is_trait_or_closed_requirement(program, applied.target)
        && program.trait_machine_signature(applied.target).is_some()
    {
        let mut arguments = program
            .expression_table
            .static_machine_application_arguments(applied.application)
            .to_vec();
        let result = apply_requirement(program, site, &applied, &mut arguments, generated);
        index.mark_closed_requirements_dirty();
        return result;
    }
    if index.is_static_machine_contract(program, applied.target)
        && let Some(contract) = program.retained_static_machine_contract(applied.target)
    {
        let declaration = contract.signature().symbol;
        let parameters = program.state_signature_type_parameters(contract.signature());
        let arguments = program
            .expression_table
            .static_machine_application_arguments(applied.application);
        if !parameters.is_empty() || !arguments.is_empty() {
            let parameters = parameters.to_vec();
            let arguments = arguments.to_vec();
            return bind_callable_parameter(
                program,
                &applied,
                declaration,
                &parameters,
                &arguments,
            );
        }
    }
    if program
        .expression_table
        .static_machine_application_arguments(applied.application)
        .is_empty()
    {
        if let Some((callee, _)) = entered
            && index.has_proof_parameter(program, callee)
            && let Some(machine) = program.machine_by_symbol(callee)
            && let Some(proof) = program
                .machine_type_parameters(machine)
                .iter()
                .find(|parameter| {
                    matches!(parameter.kind, TypeParameterKind::Proof { .. })
                        && program.symbols.symbols().nodes().is_valid(parameter.symbol)
                        && program.symbols.get(parameter.symbol).parent == machine.symbol
                })
        {
            return Err(Stop::Rejected(format!(
                "call to `{}` must explicitly supply the proof argument `{}`",
                machine.name.as_str(),
                proof.name.as_str()
            )));
        }
        return Ok(());
    }
    // Only an application of a declared machine with parameters is a
    // request to specialize. Static arguments given to anything else (a
    // type query, a requirement of a trait) belong to whoever reads that
    // call, and a call already entering a generated machine was served.
    let Some((callee, names_state)) = entered else {
        return Ok(());
    };
    let Some(machine) = program.machine_by_symbol(callee) else {
        let mut arguments = program
            .expression_table
            .static_machine_application_arguments(applied.application)
            .to_vec();
        if program
            .evidence_requirement_declaration(applied.target)
            .is_ok_and(|requirement| requirement.is_some())
        {
            return bind_requirement(program, &applied, &arguments);
        }
        let result = apply_requirement(program, site, &applied, &mut arguments, generated);
        index.mark_closed_requirements_dirty();
        return result;
    };
    if !machine_has_callable_parameters(machine) {
        if program
            .executable_application_template(callee)
            .map_err(Stop::Defect)?
            .is_none()
        {
            return Ok(());
        }
        let arguments = program
            .expression_table
            .static_machine_application_arguments(applied.application)
            .to_vec();
        return enter_generated(program, site, &applied, callee, &arguments);
    }
    // A declaration query reads its actual type or callable operand; it
    // does not execute this generic declaration's placeholder body. Check
    // that ownership only for requests that would otherwise specialize.
    if let Some(call) = site.call(program)
        && crate::source_state::reflection::construction::declaration_query_argument_role(
            program, call,
        ) == StaticArgumentRole::DeclarationDescription
    {
        return Ok(());
    }
    // Collect the callable parameters only for a specialization request.
    let parameters = program.machine_callable_parameters(machine);
    let mut arguments = program
        .expression_table
        .static_machine_application_arguments(applied.application)
        .to_vec();
    if parameters.len() != arguments.len() {
        arguments = remaining_arguments(
            program,
            callee,
            &parameters,
            &arguments,
            applied.application,
        )?;
        if let Some(call) = site.static_fields_mut(program) {
            *call.arguments = arguments.clone().into_boxed_slice();
        }
        if parameters.len() != arguments.len() {
            return Err(unserved(
                "a static call needs one argument for each remaining binder",
            ));
        }
    }
    let supplying_owner = program
        .expression_table
        .static_machine_application(applied.application)
        .lexical_owner;
    if super::applied_conformances::close_static_arguments(
        program,
        &mut arguments,
        supplying_owner,
        generated,
    )? {
        index.mark_closed_requirements_dirty();
        program
            .expression_table
            .set_static_machine_application_arguments(applied.application, &arguments);
        if let Some(call) = site.static_fields_mut(program) {
            *call.arguments = arguments.clone().into_boxed_slice();
        }
    }
    let allow_runtime_values = !matches!(site, Site::MachineValue(_));
    let before_machines = program.machines().len();
    match specialize_application_with_mode(
        program,
        callee,
        &parameters,
        applied.application,
        &mut arguments,
        generated,
        allow_runtime_values,
    )? {
        Some((machine, state)) => {
            if program.machines().len() != before_machines {
                index.mark_closed_requirements_dirty();
            }
            site.enter_with_runtime_arguments(
                program,
                if names_state { state } else { machine },
                applied.application,
            );
        }
        None => {
            if program.machines().len() != before_machines {
                index.mark_closed_requirements_dirty();
            }
            if let Some(call) = site.static_fields_mut(program) {
                *call.arguments = arguments.into_boxed_slice();
            }
        }
    }
    Ok(())
}

/// Named callback applications and ordinary calls close through the same
/// binding, contract and executable-entry receipts. No runtime environment is
/// introduced when a callback supplies its own static arguments.
pub(super) fn specialize_application(
    program: &mut TypedTrees,
    callee: SymbolHandle,
    parameters: &[TypeParameter],
    application: StaticMachineApplicationHandle,
    arguments: &mut [StaticMachineArgument],
    generated: &mut GeneratedMachines,
) -> Served<Option<(SymbolHandle, SymbolHandle)>> {
    specialize_application_with_mode(
        program,
        callee,
        parameters,
        application,
        arguments,
        generated,
        false,
    )
}

pub(super) fn specialize_application_with_mode(
    program: &mut TypedTrees,
    callee: SymbolHandle,
    parameters: &[TypeParameter],
    application: StaticMachineApplicationHandle,
    arguments: &mut [StaticMachineArgument],
    generated: &mut GeneratedMachines,
    allow_runtime_values: bool,
) -> Served<Option<(SymbolHandle, SymbolHandle)>> {
    // Closing a callback can generate a machine and rewrite the retained
    // arguments. Validate both tuples before processing even the first pair.
    let table = &program.expression_table;
    if !table.static_machine_application_is_valid(application) {
        return Err(unserved("specialization lost its static application"));
    }
    if parameters.len() != arguments.len()
        || table
            .static_machine_application_arguments(application)
            .len()
            != arguments.len()
    {
        return Err(unserved(
            "specialization needs one argument for each declared static parameter",
        ));
    }
    let mut open_callback = false;
    let mut any_argument_changed = false;
    for (parameter, argument) in parameters.iter().zip(arguments.iter_mut()) {
        // An instantiated theorem citation, such as `above::<0u8>`, names the
        // machine generated for those arguments, exactly as a callback does.
        // Its contract is then the one checked against the alias; a citation
        // left open here is still refused when stage 05 reads it.
        let closes = match parameter.kind {
            TypeParameterKind::Machine { .. } => true,
            TypeParameterKind::Proof { .. } => {
                argument.const_literal.is_none() && argument.evidence_projection.is_none()
            }
            _ => false,
        };
        if closes && argument.application.is_some() {
            any_argument_changed = true;
            if !close_machine_argument(program, application, argument, generated)?
                && matches!(parameter.kind, TypeParameterKind::Machine { .. })
            {
                open_callback = true;
            }
        }
    }
    if any_argument_changed {
        program
            .expression_table
            .set_static_machine_application_arguments(application, arguments);
    }
    let supplying_owner = program
        .expression_table
        .static_machine_application(application)
        .lexical_owner;
    let mut supplying_is_generic: Option<bool> = None;
    let lifetime_result = program
        .static_application_lifetimes_for_declaration(application, callee)
        .map(std::borrow::Cow::into_owned);
    let explicit_lifetimes = lifetime_result.as_deref().unwrap_or(&[]);
    let mut operands = Vec::with_capacity(parameters.len());
    let mut has_proof_parameter = false;
    let mut has_runtime_value = false;
    for (parameter, argument) in parameters.iter().zip(arguments.iter()) {
        if matches!(parameter.kind, TypeParameterKind::Proof { .. }) {
            has_proof_parameter = true;
            continue;
        }
        let operand = match Operand::read_after_with_lifetimes(
            program,
            parameter,
            argument,
            supplying_owner,
            &operands,
            explicit_lifetimes,
        ) {
            Ok(operand) => operand,
            Err(Stop::Unserved(_))
                if *supplying_is_generic.get_or_insert_with(|| {
                    program
                        .machine_by_symbol(supplying_owner)
                        .is_some_and(machine_has_callable_parameters)
                }) && !crate::source_state::domain::static_argument_is_closed(
                    program, argument,
                ) =>
            {
                return Ok(None);
            }
            Err(stop) => return Err(stop),
        };
        if let StaticMachineBindingValue::RuntimeValue {
            subject,
            expression,
            ..
        } = operand.value
        {
            if !allow_runtime_values {
                let value = if subject.is_valid() {
                    program.symbols.name(subject).to_owned()
                } else {
                    program
                        .expression_table
                        .expression(expression)
                        .display_name(&program.expression_table)
                };
                return Err(Stop::Rejected(format!(
                    "runtime value `{value}` cannot be bound to `{}` in a static-only application",
                    program.symbols.name(parameter.symbol),
                )));
            }
            has_runtime_value = true;
        }
        operands.push(operand);
    }
    if has_runtime_value
        && program
            .machine_by_symbol(callee)
            .is_some_and(|machine| is_erased_proof_machine(program, machine))
    {
        return Ok(None);
    }
    Operand::require_nominal_callbacks_with_lifetimes(
        program,
        parameters,
        &operands,
        supplying_owner,
        explicit_lifetimes,
    )?;
    // Explicit groups keep the original callable's formals and the caller's
    // supplying scope. Authenticate that relation before copying; absent groups
    // still leave ordinary invocation lifetime inference to the call checker.
    lifetime_result.map_err(unserved)?;
    program
        .expression_table
        .static_machine_application_mut(application)
        .binding_declaration = callee;
    if has_proof_parameter {
        // Evidence keeps its declared position and actual citation. It never
        // chooses a generated executable body or enters a specialization key.
        let mut computational = operands.iter();
        let bindings = parameters
            .iter()
            .zip(arguments.iter())
            .map(|(parameter, argument)| {
                let value = if matches!(parameter.kind, TypeParameterKind::Proof { .. }) {
                    StaticMachineBindingValue::Proof(argument.clone())
                } else {
                    computational
                        .next()
                        .expect("every computational parameter was read above")
                        .supplied_value(program, supplying_owner)?
                };
                Ok(
                    crate::source_state::static_applications::StaticMachineBinding {
                        parameter: parameter.symbol,
                        value,
                    },
                )
            })
            .collect::<Served<Vec<_>>>()?;
        program
            .expression_table
            .set_static_machine_application_bindings(application, &bindings);
        return Ok(None);
    }
    bind(program, application, &operands)?;
    if !specializes_sealed_header(program, callee)
        && program
            .compiler_primitive_schema(callee)
            .map_err(|_| unserved("compiler primitive has no complete authenticated schema"))?
            .is_some()
    {
        return Ok(None);
    }
    // An argument that names a parameter of the enclosing generic machine
    // leaves the application open: it is closed in each machine generated
    // from that one, where the parameter is replaced.
    // A helper can mention a map binder in its body or signature even
    // when its own arguments are all concrete. Close it in the selected tree.
    if open_callback
        || operands.iter().any(|operand| operand.is_open(program))
        || program
            .enclosing_source_conformance(callee)
            .is_some_and(|map| !map.type_parameters.is_empty())
    {
        return Ok(None);
    }
    program
        .prepare_static_callback_requirements(application)
        .map_err(unserved)?;
    let registration = program
        .expression_table
        .static_machine_application(application)
        .registration_operation;
    let requirement = if registration.is_valid() {
        program
            .closed_requirement_application(registration)
            .map(|closed| closed.signature.symbol)
    } else {
        None
    };
    let entry = generated.get_or_generate_operands(callee, requirement, &operands, || {
        generate(program, callee, application, &operands)
    })?;
    Ok(Some((entry.machine, entry.state)))
}

pub(super) fn prepare_native_code_layout(
    program: &mut TypedTrees,
    holder: SymbolHandle,
    site: Site,
    generated: &mut GeneratedMachines,
) -> Served<()> {
    match site {
        Site::Expression(handle) => {
            let crate::source_state::expression::ExpressionNode::Call(call) =
                program.expression_table.expression(handle)
            else {
                return Ok(());
            };
            if let Some(request) = call.native_code_layout.as_ref() {
                if request.operand.application.is_none() {
                    return Ok(());
                }
                let mut operand = request.operand.clone();
                close_machine_argument_with_owner(program, holder, &mut operand, generated)?;
                if let crate::source_state::expression::ExpressionNode::Call(call) =
                    program.expression_table.expression_mut(handle)
                    && let Some(request) = call.native_code_layout.as_mut()
                {
                    request.operand = operand;
                }
                return Ok(());
            }
            if call.machine_arguments.len() == 1
                && call.machine_arguments[0].application.is_some()
                && !call.receiver.is_valid()
                && call.arguments.is_empty()
                && program
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                    == Some(symbols::BuiltinFunction::AddressOf)
            {
                let mut operand = call.machine_arguments[0].clone();
                close_machine_argument_with_owner(program, holder, &mut operand, generated)?;
                if let crate::source_state::expression::ExpressionNode::Call(call) =
                    program.expression_table.expression_mut(handle)
                    && let Some(slot) = call.machine_arguments.first_mut()
                {
                    *slot = operand;
                }
            }
        }
        Site::Statement(handle) => {
            let crate::source_state::statement::StatementNode::Call(call) =
                program.statement_table.statement(handle)
            else {
                return Ok(());
            };
            if call.machine_arguments.len() == 1
                && call.machine_arguments[0].application.is_some()
                && call.receiver.is_empty()
                && call.arguments.is_empty()
                && program
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                    == Some(symbols::BuiltinFunction::AddressOf)
            {
                let mut operand = call.machine_arguments[0].clone();
                close_machine_argument_with_owner(program, holder, &mut operand, generated)?;
                if let Some(call) = program.statement_table.call_mut(handle)
                    && let Some(slot) = call.machine_arguments.first_mut()
                {
                    *slot = operand;
                }
            }
        }
        Site::MachineValue(_) => {}
    }
    Ok(())
}

pub(super) fn close_machine_argument(
    program: &mut TypedTrees,
    supplying: StaticMachineApplicationHandle,
    argument: &mut StaticMachineArgument,
    generated: &mut GeneratedMachines,
) -> Served<bool> {
    let owner = program
        .expression_table
        .static_machine_application(supplying)
        .lexical_owner;
    close_machine_argument_with_owner(program, owner, argument, generated)
}

pub(super) fn close_machine_argument_with_owner(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    argument: &mut StaticMachineArgument,
    generated: &mut GeneratedMachines,
) -> Served<bool> {
    let Some(selected) = argument.application.as_ref() else {
        return Ok(true);
    };
    if argument.evidence_projection.is_some() || argument.const_literal.is_some() {
        return Err(unserved(
            "a static callback application needs an exact named machine and its static arguments",
        ));
    }
    if selected.member.is_valid() {
        let Some(conformance) = program.conformance_by_symbol(argument.symbol).cloned() else {
            return Err(unserved(
                "a static callback application needs an exact named machine and its static arguments",
            ));
        };
        if !selected.arguments.is_empty() || !conformance.type_parameters.is_empty() {
            return Err(unserved(
                "a static callback application needs an exact named machine and its static arguments",
            ));
        }
        if selected.lifetime_arguments.len() != conformance.lifetime_parameters.len() {
            return Err(Stop::Rejected(format!(
                "callback implementation `{}` expects {} lifetime argument(s), got {}",
                program.symbols.name(conformance.symbol),
                conformance.lifetime_parameters.len(),
                selected.lifetime_arguments.len(),
            )));
        }
        let conformance_lifetimes = selected.lifetime_arguments.clone();
        for lifetime in &conformance_lifetimes {
            if crate::source_state::type_identity::lifetime_parameter_identity(
                program,
                owner,
                lifetime.as_str(),
            )
            .is_none()
            {
                return Err(Stop::Rejected(format!(
                    "callback lifetime argument `'{}` is not in scope",
                    lifetime.as_str(),
                )));
            }
        }
        let Some(mut member_arg) = program
            .expression_table
            .static_member(selected.member)
            .cloned()
        else {
            return Err(unserved(
                "a static callback application lost its implementation member",
            ));
        };
        let member_closed = if member_arg.application.is_some() {
            close_machine_argument_with_owner(program, owner, &mut member_arg, generated)?
        } else {
            true
        };
        if !member_closed {
            return Ok(false);
        }
        if member_arg.application.is_some() {
            return Err(unserved(
                "a static callback application needs an exact named machine and its static arguments",
            ));
        }
        let resolved_symbol = if let Some((member_machine, names_state)) =
            entered_machine(program, member_arg.symbol)
        {
            let mut rows = conformance
                .rows
                .iter()
                .filter(|row| row.realization_machine == member_machine);
            let Some(row) = rows.next() else {
                return Err(unserved(
                    "a static callback application names no realization of that implementation",
                ));
            };
            if rows.next().is_some() {
                return Err(unserved(
                    "a static callback application matches multiple realizations",
                ));
            }
            if names_state {
                row.realization_state
            } else {
                row.realization_machine
            }
        } else {
            let mut rows = conformance
                .rows
                .iter()
                .filter(|row| row.requirement == member_arg.symbol);
            let Some(row) = rows.next() else {
                return Err(unserved(
                    "a static callback application names no realization of that implementation",
                ));
            };
            if rows.next().is_some() {
                return Err(unserved(
                    "a static callback application matches multiple realizations",
                ));
            }
            row.realization_machine
        };
        argument.symbol = resolved_symbol;
        if member_arg.authored_selection.is_some() {
            argument.authored_selection = member_arg.authored_selection;
        }
        if !member_arg.path.is_empty() {
            argument.path = member_arg.path;
        }
        argument.type_reference = TypeReferenceHandle::invalid();
        argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
        argument.application = if conformance_lifetimes.is_empty() {
            None
        } else {
            Some(Box::new(
                crate::source_state::expression::StaticSymbolApplication {
                    member: Default::default(),
                    lifetime_arguments: conformance_lifetimes,
                    arguments: Box::default(),
                },
            ))
        };
        return Ok(true);
    }
    if argument.type_reference.is_valid()
        && !matches!(program.type_reference_table.type_reference(argument.type_reference),
            TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol)
        && !matches!(program.type_reference_table.type_reference(argument.type_reference),
            TypeReferenceNode::Generic { base_symbol, arguments, .. }
                if *base_symbol == argument.symbol && arguments.is_empty())
    {
        return Err(unserved(
            "a static callback application needs an exact named machine and its static arguments",
        ));
    }
    let Some((callee, names_state)) = entered_machine(program, argument.symbol) else {
        return Err(unserved(
            "a static callback application has no declared machine",
        ));
    };
    let machine = program.machine_by_symbol(callee).ok_or(unserved(
        "a static callback application has no body-bearing declaration",
    ))?;
    let callback_lifetimes = selected.lifetime_arguments.clone();
    if !callback_lifetimes.is_empty() {
        let declared_lifetime_count = if !machine.lifetime_parameters.is_empty() {
            machine.lifetime_parameters.len()
        } else if let Some((conformance, _)) = program.owned_conformance_realization(callee) {
            conformance.lifetime_parameters.len()
        } else {
            0
        };
        if callback_lifetimes.len() != declared_lifetime_count {
            return Err(Stop::Rejected(format!(
                "callback `{}` expects {} lifetime argument(s), got {}",
                program.symbols.name(callee),
                declared_lifetime_count,
                callback_lifetimes.len(),
            )));
        }
        for lifetime in &callback_lifetimes {
            if crate::source_state::type_identity::lifetime_parameter_identity(
                program,
                owner,
                lifetime.as_str(),
            )
            .is_none()
            {
                return Err(Stop::Rejected(format!(
                    "callback lifetime argument `'{}` is not in scope",
                    lifetime.as_str(),
                )));
            }
        }
    }
    if !machine_has_callable_parameters(machine) && selected.arguments.is_empty() {
        if callback_lifetimes.is_empty()
            && program
                .executable_application_template(callee)
                .map_err(Stop::Defect)?
                .is_none()
        {
            return Err(unserved(
                "a static callback application binds no declared parameter",
            ));
        }
        argument.type_reference = TypeReferenceHandle::invalid();
        argument.application = if callback_lifetimes.is_empty() {
            None
        } else {
            Some(Box::new(
                crate::source_state::expression::StaticSymbolApplication {
                    member: Default::default(),
                    lifetime_arguments: callback_lifetimes,
                    arguments: Box::default(),
                },
            ))
        };
        argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
        return Ok(true);
    }
    let parameters = program.machine_callable_parameters(machine);
    let mut arguments = if parameters.len() != selected.arguments.len() {
        remaining_arguments(
            program,
            callee,
            &parameters,
            &selected.arguments,
            StaticMachineApplicationHandle::invalid(),
        )?
    } else {
        selected.arguments.to_vec()
    };
    if parameters.len() != arguments.len() {
        return Err(unserved(
            "a static callback needs one argument for each declared binder",
        ));
    }
    if parameters.is_empty() {
        if callback_lifetimes.is_empty()
            && program
                .executable_application_template(callee)
                .map_err(Stop::Defect)?
                .is_none()
        {
            return Err(unserved(
                "a static callback application binds no declared parameter",
            ));
        }
        argument.type_reference = TypeReferenceHandle::invalid();
        argument.application = if callback_lifetimes.is_empty() {
            None
        } else {
            Some(Box::new(
                crate::source_state::expression::StaticSymbolApplication {
                    member: Default::default(),
                    lifetime_arguments: callback_lifetimes,
                    arguments: Box::default(),
                },
            ))
        };
        argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
        return Ok(true);
    }
    let target = match argument.path.last() {
        Some(name) => name.clone(),
        None => program
            .machine_by_symbol(callee)
            .expect("validated callback declaration")
            .name
            .clone(),
    };
    let application = program.expression_table.retain_static_machine_application(
        argument.symbol,
        target,
        &arguments,
    );
    program
        .expression_table
        .static_machine_application_mut(application)
        .lexical_owner = owner;
    let Some((machine, state)) = specialize_application(
        program,
        callee,
        &parameters,
        application,
        &mut arguments,
        generated,
    )?
    else {
        argument.authored_machine_application = application;
        // Nested arguments may themselves have prepared open applications.
        // Keep the exact tuple that produced the retained bindings.
        argument
            .application
            .as_mut()
            .ok_or(Stop::Defect("open callback lost its source application"))?
            .arguments = arguments.into_boxed_slice();
        return Ok(false);
    };
    // Its receipt now retains the complete application. The operand selects
    // that exact executable entry and keeps the original authored occurrence.
    argument.symbol = if names_state { state } else { machine };
    argument.type_reference = TypeReferenceHandle::invalid();
    argument.application = if callback_lifetimes.is_empty() {
        None
    } else {
        Some(Box::new(
            crate::source_state::expression::StaticSymbolApplication {
                member: Default::default(),
                lifetime_arguments: callback_lifetimes,
                arguments: Box::default(),
            },
        ))
    };
    argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
    Ok(true)
}

/// A copied nested declaration has already received its enclosing arguments.
/// Authenticate those arguments against its actual selection before removing
/// them from this new call. Its independent binders keep their own arguments;
/// the two applications retain the complete context through their receipts.
/// A direct call also retains forwarded machine binders. A callback supplies
/// its own argument tuple and has no call application to update.
pub(super) fn remaining_arguments(
    program: &mut TypedTrees,
    callee: SymbolHandle,
    copied_parameters: &[TypeParameter],
    arguments: &[StaticMachineArgument],
    call_application: StaticMachineApplicationHandle,
) -> Served<Vec<StaticMachineArgument>> {
    let (template, template_parameters, binding_application) = {
        let mut rows = program.machine_specializations.for_instance(callee);
        match (rows.next(), rows.next()) {
            (Some(row), None) => (
                row.template,
                row.template_parameters,
                row.binding_application,
            ),
            _ => {
                return Err(unserved(
                    "a static call has no unique enclosing application",
                ));
            }
        }
    };
    let original = program.machine_by_symbol(template).ok_or(unserved(
        "a nested application lost its original declaration",
    ))?;
    let original_parameters = program.machine_callable_parameters(original);
    if original_parameters.len() != arguments.len() {
        return Err(unserved(
            "a nested application lost its complete source argument tuple",
        ));
    }
    let table = &program.expression_table;
    if call_application.is_valid() && !table.static_machine_application_is_valid(call_application) {
        return Err(unserved("a nested call lost its static application"));
    }
    if !table.static_machine_application_is_valid(binding_application) {
        return Err(unserved(
            "a nested application lost its enclosing declaration",
        ));
    }
    let application = table.static_machine_application(binding_application);
    let (owner, _) = entered_machine(program, application.registration_operation).ok_or(
        unserved("a nested application lost its enclosing declaration"),
    )?;
    let source = program.machine_by_symbol(owner).ok_or(unserved(
        "a nested application lost its enclosing declaration",
    ))?;
    let captured = program
        .data_type_parameters
        .span(template_parameters)
        .ok_or(unserved(
            "a nested application lost its captured binder roster",
        ))?;
    if !same_declared_binders(
        program.machine_type_parameters(source).iter(),
        captured.iter(),
    ) {
        return Err(unserved(
            "a nested application changed its enclosing binder roster",
        ));
    }
    let enclosing = program.machine_callable_parameters(source);
    let symbols = program.symbols.symbols().nodes();
    if original_parameters
        .iter()
        .chain(copied_parameters)
        .any(|parameter| !symbols.is_valid(parameter.symbol))
    {
        return Err(unserved(
            "a nested application has no argument for its binder",
        ));
    }
    let order = distinct_binder_order(&original_parameters, |parameter| parameter.symbol)
        .ok_or_else(|| unserved("a nested application repeats a source binder"))?;
    let enclosing_is_prefix = enclosing.len() <= original_parameters.len()
        && enclosing
            .iter()
            .zip(original_parameters.iter())
            .all(|(enclosing, original)| enclosing.symbol == original.symbol);
    let suffix = if enclosing_is_prefix {
        &original_parameters[enclosing.len()..]
    } else {
        &[]
    };
    let copied_is_suffix = enclosing_is_prefix
        && copied_parameters.len() == suffix.len()
        && copied_parameters
            .iter()
            .zip(suffix.iter())
            .all(|(parameter, original)| {
                program.symbols.get(parameter.symbol).generated_from == original.symbol
            });
    if copied_is_suffix {
        for (parameter, original) in copied_parameters.iter().zip(suffix.iter()) {
            if parameter.kind != original.kind || parameter.bounds != original.bounds {
                return Err(unserved(
                    "a nested application changed its independent binder's properties",
                ));
            }
        }
        bound_arguments(
            program,
            &enclosing,
            &enclosing,
            binding_application,
            &arguments[..enclosing.len()],
        )?;
        let remaining = &arguments[enclosing.len()..];
        if call_application.is_valid() {
            let table = &mut program.expression_table;
            let entry = table.static_machine_application_mut(call_application);
            if !entry.forwarded_machine_binders.is_empty() {
                let prefix_length = u32::try_from(enclosing.len()).map_err(|_| {
                    unserved("a captured prefix exceeds the argument position range")
                })?;
                let mut forwarded = std::mem::take(&mut entry.forwarded_machine_binders).into_vec();
                forwarded.retain_mut(|(position, _)| {
                    let Some(adjusted) = position.checked_sub(prefix_length) else {
                        return false;
                    };
                    *position = adjusted;
                    (adjusted as usize) < remaining.len()
                });
                entry.forwarded_machine_binders = forwarded.into_boxed_slice();
            }
            table.set_static_machine_application_arguments(call_application, remaining);
        }
        return Ok(remaining.to_vec());
    }
    let position_for = |symbol| {
        order
            .position(&original_parameters, |parameter| parameter.symbol, symbol)
            .ok_or_else(|| unserved("a nested application has no argument for its binder"))
    };
    // Substitution records caller binders in ascending source argument order.
    // Follow the exact same permutation as the arguments, including repeated
    // uses of the same caller symbol at different positions.
    let forwarded = if call_application.is_valid() {
        program
            .expression_table
            .static_machine_application(call_application)
            .forwarded_machine_binders
            .as_ref()
    } else {
        &[]
    };
    let mut remapped = Vec::with_capacity(forwarded.len().min(copied_parameters.len()));
    let mut remaining = Vec::with_capacity(copied_parameters.len());
    for parameter in copied_parameters {
        let position = position_for(program.symbols.get(parameter.symbol).generated_from)?;
        let original = &original_parameters[position];
        if parameter.kind != original.kind || parameter.bounds != original.bounds {
            return Err(unserved(
                "a nested application changed its independent binder's properties",
            ));
        }
        if !forwarded.is_empty()
            && let Ok(index) = forwarded
                .binary_search_by_key(&position, |&(source_position, _)| source_position as usize)
        {
            let destination = u32::try_from(remaining.len())
                .map_err(|_| unserved("a copied binder exceeds the argument position range"))?;
            remapped.push((destination, forwarded[index].1));
        }
        remaining.push(arguments[position].clone());
    }
    if enclosing_is_prefix {
        bound_arguments(
            program,
            &enclosing,
            &enclosing,
            binding_application,
            &arguments[..enclosing.len()],
        )?;
    } else {
        let enclosing_arguments = enclosing
            .iter()
            .map(|parameter| {
                position_for(parameter.symbol).map(|position| arguments[position].clone())
            })
            .collect::<Served<Vec<_>>>()?;
        bound_arguments(
            program,
            &enclosing,
            &enclosing,
            binding_application,
            &enclosing_arguments,
        )?;
    }
    if call_application.is_valid() {
        let table = &mut program.expression_table;
        table
            .static_machine_application_mut(call_application)
            .forwarded_machine_binders = remapped.into_boxed_slice();
        table.set_static_machine_application_arguments(call_application, &remaining);
    }
    Ok(remaining)
}

/// A lexical child has already been copied at its enclosing application's
/// arguments, while typing retained those arguments on the call too. Spend
/// them only when they select that exact existing copy. The source application
/// stays authored; no new specialization or caller fact is manufactured.
fn enter_generated(
    program: &mut TypedTrees,
    site: Site,
    applied: &Applied,
    callee: SymbolHandle,
    arguments: &[StaticMachineArgument],
) -> Served<()> {
    // The receipt table indexes instances; a duplicate receipt stays unserved.
    let row = {
        let mut receipts = program.machine_specializations.for_instance(callee);
        match (receipts.next(), receipts.next()) {
            (Some(row), None) => row,
            _ => {
                return Err(unserved(
                    "a copied callable needs exactly one specialization receipt",
                ));
            }
        }
    };
    let Some(template) = program.machine_by_symbol(row.template) else {
        return Err(unserved(
            "a copied callable receipt has no template machine",
        ));
    };
    let parameters = program.machine_callable_parameters(template);
    let table = &program.expression_table;
    let selection = table.static_machine_application(row.binding_application);
    let Some((owner, _)) = entered_machine(program, selection.registration_operation) else {
        return Err(unserved(
            "a copied callable selection does not enter an enclosing machine",
        ));
    };
    let Some(source) = program.machine_by_symbol(owner) else {
        return Err(unserved(
            "a copied callable selection has no enclosing machine declaration",
        ));
    };
    // The selection belongs to the original enclosing declaration, not an
    // unrelated application with equal rendered arguments.
    let captured = program
        .data_type_parameters
        .span(row.template_parameters)
        .ok_or(unserved(
            "a copied application lost its captured binder roster",
        ))?;
    if !same_declared_binders(
        program.machine_type_parameters(source).iter(),
        captured.iter(),
    ) || program.symbols.get(callee).generated_from != row.template
    {
        return Err(unserved(
            "a copied callable changed its captured binders or template origin",
        ));
    }
    let mut lexical = row.template;
    while lexical.is_valid() && lexical != owner {
        lexical = program.symbols.get(lexical).parent;
    }
    if lexical != owner {
        return Err(unserved(
            "a copied callable template is outside its selected lexical owner",
        ));
    }
    let binding_application = row.binding_application;
    let source_parameters = program.machine_callable_parameters(source);
    let operands = bound_arguments(
        program,
        &parameters,
        &source_parameters,
        binding_application,
        arguments,
    )?;
    if applied.application == binding_application {
        site.enter(program, applied.target);
        return Ok(());
    }
    bind(program, applied.application, &operands)?;
    site.enter_with_runtime_arguments(program, applied.target, applied.application);
    Ok(())
}

/// Capturing a binder preserves its declaration. Copying carrier and contract
/// type references does not create another binder or another application.
fn same_declared_binders<'a>(
    parameters: impl ExactSizeIterator<Item = &'a TypeParameter>,
    source: impl ExactSizeIterator<Item = &'a TypeParameter>,
) -> bool {
    parameters.len() == source.len()
        && parameters.zip(source).all(|(parameter, original)| {
            parameter.symbol.is_valid() && parameter.symbol == original.symbol
        })
}

enum BinderOrder {
    Increasing,
    ShortPermutation,
    Indexed(Box<[usize]>),
}

impl BinderOrder {
    fn position<Row>(
        &self,
        rows: &[Row],
        symbol: impl Fn(&Row) -> SymbolHandle,
        requested: SymbolHandle,
    ) -> Option<usize> {
        let key = symbol_order(requested);
        match self {
            Self::Increasing => rows
                .binary_search_by_key(&key, |row| symbol_order(symbol(row)))
                .ok(),
            Self::ShortPermutation => rows.iter().position(|row| symbol(row) == requested),
            Self::Indexed(positions) => positions
                .binary_search_by_key(&key, |&position| symbol_order(symbol(&rows[position])))
                .ok()
                .map(|index| positions[index]),
        }
    }
}

// Reject repeated declarations before comparing values, even for positional
// selections. Only long permutations need an index. Store positions alone.
fn distinct_binder_order<Row>(
    rows: &[Row],
    symbol: impl Fn(&Row) -> SymbolHandle,
) -> Option<BinderOrder> {
    let key = |position: usize| symbol_order(symbol(&rows[position]));
    if (1..rows.len()).all(|position| key(position - 1) < key(position)) {
        return Some(BinderOrder::Increasing);
    }
    if rows.len() <= 8 {
        for (position, row) in rows.iter().enumerate() {
            if rows[..position]
                .iter()
                .any(|earlier| symbol(earlier) == symbol(row))
            {
                return None;
            }
        }
        return Some(BinderOrder::ShortPermutation);
    }
    let mut positions = (0..rows.len()).collect::<Box<[_]>>();
    positions.sort_unstable_by_key(|&position| key(position));
    if positions
        .windows(2)
        .any(|pair| key(pair[0]) == key(pair[1]))
    {
        return None;
    }
    Some(BinderOrder::Indexed(positions))
}

/// Compare a requested tuple with the complete original selection, including
/// unused binders. This only acknowledges an already supplied application;
/// the caller separately authenticates its source association.
pub(super) fn bound_arguments(
    program: &mut TypedTrees,
    parameters: &[TypeParameter],
    source_parameters: &[TypeParameter],
    selection: StaticMachineApplicationHandle,
    arguments: &[StaticMachineArgument],
) -> Served<Vec<Operand>> {
    // A copied signature keeps these binder declarations even when its
    // type-reference handles differ. The operand reads below still check the
    // supplied and retained arguments under each receiving binder's kind.
    if parameters.len() != arguments.len()
        || !same_declared_binders(parameters.iter(), source_parameters.iter())
    {
        return Err(unserved(
            "a captured static argument tuple does not match its declared binders",
        ));
    }
    let table = &program.expression_table;
    if !table.static_machine_application_is_valid(selection) {
        return Err(unserved(
            "a captured selection has incomplete argument bindings",
        ));
    }
    let actual_arguments = table.static_machine_application_arguments(selection);
    let bindings = table.static_machine_application_bindings(selection);
    if actual_arguments.len() != bindings.len() || bindings.len() != source_parameters.len() {
        return Err(unserved(
            "a captured selection has incomplete argument bindings",
        ));
    }
    if parameters.is_empty() {
        return Ok(Vec::new());
    }
    let positional = bindings
        .iter()
        .zip(source_parameters)
        .all(|(binding, parameter)| binding.parameter == parameter.symbol);
    let repeated_binder = || unserved("a captured selection repeats a static binder");
    let order =
        distinct_binder_order(bindings, |binding| binding.parameter).ok_or_else(repeated_binder)?;
    if !positional {
        distinct_binder_order(parameters, |parameter| parameter.symbol)
            .ok_or_else(repeated_binder)?;
    }
    let supplying_owner = table.static_machine_application(selection).lexical_owner;
    let mut operands = Vec::with_capacity(parameters.len());
    for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
        let actual_index = if positional {
            index
        } else {
            let bindings = program
                .expression_table
                .static_machine_application_bindings(selection);
            order
                .position(bindings, |binding| binding.parameter, parameter.symbol)
                .ok_or_else(|| {
                    unserved("a captured selection has no argument for the requested binder")
                })?
        };
        let actual = program
            .expression_table
            .static_machine_application_arguments(selection)[actual_index]
            .clone();
        let operand =
            Operand::read_after(program, parameter, argument, supplying_owner, &operands)?;
        let existing =
            Operand::read_after(program, parameter, &actual, supplying_owner, &operands)?;
        if operand.is_open(program)
            || operand.identity != existing.identity
            || existing.is_open(program)
        {
            return Err(unserved(
                "a captured static argument is open or differs from its selected value",
            ));
        }
        operands.push(operand);
    }
    Operand::require_nominal_callbacks(program, parameters, &operands, supplying_owner)?;
    Ok(operands)
}

/// An erased proof/theorem machine has no return value, at least one entry
/// parameter, and every entry parameter marked `[erased]`. Its value binders
/// are logical quantifiers read directly by Stage 05's theorem reader, never
/// runtime parameters promoted into a shared executable body.
fn is_erased_proof_machine(
    program: &TypedTrees,
    machine: &crate::source_state::machine::Machine,
) -> bool {
    program
        .machine_states(machine)
        .first()
        .is_some_and(|entry| {
            !entry.return_type.is_valid()
                && program
                    .state_parameters
                    .span(entry.parameters)
                    .is_some_and(|formals| {
                        !formals.is_empty()
                            && formals.iter().all(|formal| {
                                formal.relevance == language_core::BindingRelevance::Erased
                            })
                    })
        })
}
