//! The installer cites a registrar requirement as metadata. Close the same
//! requirement application an ordinary call would, keeping its receiving
//! trait, local arguments and original installation occurrence together.

use super::sites::{Applied, Site};
use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionNode, PreparedInterruptRegistration};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
use language_core::sealed_intrinsics::SealedIntrinsic;
use language_core::static_interrupts::StaticInterruptOperation;
use typed_trees::static_operand_binding::{self, Served, unserved};

fn call_installed_interrupt(
    program: &TypedTrees,
    site: Site,
) -> Option<&crate::source_state::expression::InstalledInterruptOperationRequest> {
    match site.call(program) {
        Some(StaticArgumentCall::Expression(_, call)) => {
            call.installed_interrupt_operation.as_deref()
        }
        Some(StaticArgumentCall::Statement(call)) => call.installed_interrupt_operation.as_deref(),
        None => None,
    }
}

fn caller_is_open(program: &TypedTrees, caller: symbols::SymbolHandle) -> bool {
    program
        .machine_by_own_or_state_symbol(caller)
        .is_some_and(|machine| {
            let parent = program.symbols.get(machine.symbol).parent;
            !machine.type_parameters.is_empty()
                || (parent.is_valid()
                    && program
                        .conformance_by_symbol(parent)
                        .is_some_and(|conformance| !conformance.type_parameters.is_empty()))
        })
}

pub(super) fn prepare_registrar(
    program: &mut TypedTrees,
    site: Site,
    installer: &Applied,
) -> Served<()> {
    if call_installed_interrupt(program, site).is_none() {
        return Ok(());
    }
    let declaration = program
        .machine_by_own_or_state_symbol(installer.target)
        .ok_or(unserved(
            "interrupt installation has no boundary declaration",
        ))?;
    if program.sealed_callable(declaration.symbol)
        != Some(SealedIntrinsic::StaticInterrupt(
            StaticInterruptOperation::Install,
        ))
    {
        return Err(unserved(
            "interrupt registration does not belong to the sealed installer",
        ));
    }
    let request = call_installed_interrupt(program, site)
        .cloned()
        .expect("checked installed_interrupt_operation above");
    let caller = program
        .expression_table
        .static_machine_application(installer.application)
        .lexical_owner;
    let sources = program
        .symbols
        .toolchain_source_identities()
        .map_err(unserved)?;
    let timer_slot = program
        .private_callback_slot_selection(&request.timer_slot, caller, sources)
        .map_err(unserved)?;
    let mut requirement = &request.registrar;
    let receiver = request
        .registrar
        .application
        .as_deref()
        .filter(|applied| applied.member.is_valid());
    if let Some(receiver) = receiver {
        if request.registrar.symbol != request.registrar_trait {
            return Err(unserved(
                "interrupt registrar operand names another receiving trait",
            ));
        }
        requirement = program
            .expression_table
            .static_member(receiver.member)
            .ok_or(unserved("interrupt registrar lost its requirement member"))?;
    }
    let method = requirement.application.as_deref();
    if method
        .is_some_and(|method| method.member.is_valid() || !method.lifetime_arguments.is_empty())
    {
        return Err(unserved(
            "interrupt registrar needs its complete requirement application",
        ));
    }
    let target = requirement.symbol;
    let method_arguments = method.map_or_else(Vec::new, |applied| applied.arguments.to_vec());
    let (method_owner, header) = program
        .trait_machine_signature(target)
        .ok_or(unserved("interrupt registrar has no original requirement"))?;
    if !method_owner.is_boundary {
        return Err(unserved(
            "interrupt registrar must be a boundary requirement",
        ));
    }
    let method_owner = method_owner.symbol;
    let header_has_binders =
        !header.type_parameters.is_empty() || !header.lifetime_parameters.is_empty();
    let method_name = request.prepared.is_none().then(|| header.name.clone());
    let trait_arguments = if let Some(receiver) = receiver {
        let mut resolved = Vec::with_capacity(receiver.arguments.len());
        for argument in &receiver.arguments {
            resolved.push(
                program
                    .static_operand_type_reference_in_scope(argument, caller)
                    .map_err(unserved)?,
            );
        }
        resolved
    } else {
        Vec::new()
    };
    program
        .require_owned_application_operands(&trait_arguments, caller)
        .map_err(unserved)?;
    let receiving = program
        .trait_definition_by_symbol(request.registrar_trait)
        .ok_or(unserved("interrupt registrar lost its receiving trait"))?;
    let scope = AppliedTraitScope::new(
        program,
        receiving,
        TraitApplicationArguments {
            lexical_owner: caller,
            enclosing_data_applications: &[],
            arguments: &trait_arguments,
            lifetimes: receiver.map_or(&[][..], |receiver| receiver.lifetime_arguments.as_ref()),
        },
    )
    .ok_or(unserved(
        "interrupt registrar needs its exact receiving trait arguments",
    ))?;
    if let Some(previous) = request.prepared.as_deref()
        && (previous.receiving_scope.supplying_owner() != caller
            || previous.timer_slot != timer_slot
            || previous
                .receiving_scope
                .scope(program)
                .is_none_or(|old| !old.same_application(program, &scope)))
    {
        return Err(unserved(
            "prepared interrupt registration lost its receiving scope or private slot",
        ));
    }
    let receiving = scope.environment();
    let declaring = scope
        .declaring_scope(program, method_owner)
        .ok_or(unserved(
            "interrupt registrar is outside its receiving trait",
        ))?;
    let needs_closed = header_has_binders || !declaring.keeps_declared_signatures(program);
    let declaring = declaring.environment();
    let application = if let Some(prepared) = request.prepared.as_deref() {
        if !program
            .expression_table
            .static_machine_application_is_valid(prepared.application)
        {
            return Err(unserved(
                "prepared interrupt registrar lost its original call or receiving scope",
            ));
        }
        let previous = program
            .expression_table
            .static_machine_application(prepared.application);
        if previous.lexical_owner != caller
            || previous.registration_operation != target
            || program
                .expression_table
                .static_machine_application_arguments(prepared.application)
                != method_arguments
        {
            return Err(unserved(
                "prepared interrupt registrar belongs to another source application",
            ));
        }
        prepared.application
    } else {
        let name = method_name.expect("captured header name for unprepared registration");
        let application = program.expression_table.retain_static_machine_application(
            target,
            name,
            &method_arguments,
        );
        let row = program
            .expression_table
            .static_machine_application_mut(application);
        row.lexical_owner = caller;
        row.binding_declaration = target;
        application
    };
    let closed = static_operand_binding::prepare_requirement_in_scope(
        program,
        &declaring,
        target,
        application,
        &method_arguments,
    )?;
    let selected = match closed {
        Some(closed) => closed,
        None if !needs_closed && method_arguments.is_empty() => target,
        None if request.prepared.is_none() && caller_is_open(program, caller) => return Ok(()),
        None => {
            return Err(unserved(
                "interrupt registrar still has an open requirement operand",
            ));
        }
    };
    if let Some(previous) = request.prepared.as_deref() {
        return if previous.target == selected {
            Ok(())
        } else {
            Err(unserved(
                "prepared interrupt registrar changed its selected requirement",
            ))
        };
    }
    let receiving = receiving.retain(program).map_err(unserved)?;
    let mut late_selections = Vec::new();
    if let Some(occurrence) = request.registrar_selection {
        late_selections.push((occurrence, target));
    }
    collect_late_static_argument_selections(program, &request.registrar, &mut late_selections);
    collect_late_static_argument_selections(program, &request.timer_slot, &mut late_selections);
    for (occurrence, symbol) in late_selections {
        finalize_late_static_selection(program, occurrence, symbol);
    }
    let request = match site {
        Site::Expression(id) => match program.expression_table.expression_mut(id) {
            ExpressionNode::Call(call) => call.installed_interrupt_operation.as_mut(),
            _ => None,
        },
        Site::Statement(id) => program
            .statement_table
            .call_mut(id)
            .and_then(|call| call.installed_interrupt_operation.as_mut()),
        Site::MachineValue(_) => None,
    }
    .ok_or(unserved("interrupt registration lost its source call"))?;
    request.prepared = Some(Box::new(PreparedInterruptRegistration {
        application,
        target: selected,
        receiving_scope: receiving,
        timer_slot,
    }));
    Ok(())
}

fn finalize_late_static_selection(
    program: &mut TypedTrees,
    occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    symbol: symbols::SymbolHandle,
) {
    use source_declarations::declaration_selection::{
        AuthoredDeclarationSelectionLateBinding as Late,
        AuthoredDeclarationSelectionTarget as Target,
    };
    if !symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(symbol) {
        return;
    }
    if program
        .authored_declaration_selections()
        .get(occurrence)
        .is_some_and(|row| row.target() == Target::LateBound(Late::CheckedStaticArgument))
    {
        let _ = program.finalize_authored_declaration_selection(
            occurrence,
            Late::CheckedStaticArgument,
            symbol,
        );
    }
}

fn collect_late_static_argument_selections(
    program: &TypedTrees,
    argument: &crate::source_state::expression::StaticMachineArgument,
    out: &mut Vec<(
        source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        symbols::SymbolHandle,
    )>,
) {
    if let Some(occurrence) = argument.authored_selection {
        out.push((occurrence, argument.symbol));
    }
    if let Some(application) = argument.application.as_deref() {
        for nested in application.arguments.iter() {
            collect_late_static_argument_selections(program, nested, out);
        }
        if application.member.is_valid()
            && let Some(member) = program.expression_table.static_member(application.member)
        {
            collect_late_static_argument_selections(program, member, out);
        }
    }
}
