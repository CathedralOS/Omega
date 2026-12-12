//! Publish checked callback applications and installed interrupt registrations
//! into `TerminalModule.interfaces`.
//!
//! Every `StaticInterruptInstall` and `StaticInterruptBeginCompletion` call
//! retains its nominal helper callbacks in `module.interfaces.callback_applications`
//! (`entry_admitted: false`, `boundary: None`), and every `StaticInterruptInstall`
//! call publishes its `TerminalInstalledInterruptRegistration` with its admitted
//! hardware-arrival callbacks (`entry_admitted: true`, `boundary: Some(...)`).

use super::{NominalDeclarationIdentity, TerminalIdentityTableBuilder, nominal};
use crate::source_state::data::MachineParameterContract;
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::trait_definition::AppliedTraitScope;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use symbols::SymbolHandle;
use terminal_psi::{
    CheckedBoundaryExecution, CheckedMachineDeclaration, OperationKind,
    TerminalCallbackApplication, TerminalInstalledInterruptRegistration, TerminalModule,
};

pub(super) fn publish(
    program: &crate::read::Program<'_>,
    sites: &[(MachineId, OperationId, usize)],
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    let typed = program.typed;
    let has_static_interrupt_calls = module.interfaces.boundary_machines.iter().any(|boundary| {
        boundary.declaration.as_ref().is_some_and(|decl| {
            matches!(
                decl.execution,
                CheckedBoundaryExecution::StaticInterruptInstall
                    | CheckedBoundaryExecution::StaticInterruptBeginCompletion
            )
        })
    });
    if !has_static_interrupt_calls
        && sites.is_empty()
        && program.native_callback_boundaries.is_empty()
    {
        return Ok(());
    }
    let symbol_key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
    let machine_declarations: Vec<((u32, u32), &CheckedMachineDeclaration)> =
        if has_static_interrupt_calls {
            let mut entries: Vec<((u32, u32), &CheckedMachineDeclaration)> = module
                .machines
                .iter()
                .filter_map(|machine| {
                    Some((
                        symbol_key(*program.symbols.get(machine.id)?),
                        machine.declaration.as_ref()?,
                    ))
                })
                .collect();
            if entries.len() > 1 && !entries.is_sorted_by_key(|(key, _)| *key) {
                entries.sort_unstable_by_key(|(key, _)| *key);
            }
            entries
        } else {
            Vec::new()
        };
    let lookup_by_symbol = |symbol: SymbolHandle| -> Option<&CheckedMachineDeclaration> {
        let key = symbol_key(symbol);
        let start = machine_declarations.partition_point(|(id, _)| *id < key);
        let (id, declaration) = *machine_declarations.get(start)?;
        if id != key
            || machine_declarations
                .get(start + 1)
                .is_some_and(|(next, _)| *next == key)
        {
            return None;
        }
        Some(declaration)
    };
    let mut resolved_sources: Option<&[(source_text::SourceId, [u8; 32])]> = None;

    let mut next_application_index = module
        .interfaces
        .callback_applications
        .iter()
        .chain(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|registration| &registration.callbacks),
        )
        .map(|row| row.application_index)
        .max()
        .map_or(0, |max| max.saturating_add(1));

    let mut new_callback_applications = Vec::new();
    let mut new_registrations = Vec::new();
    let mut install_service_names: Option<(&'static str, Option<String>)> = None;

    for machine in &module.machines {
        for operation in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                continue;
            };
            let Some(boundary_decl) = module.boundary_machine(boundary) else {
                continue;
            };
            let Some(checked) = boundary_decl.declaration.as_ref() else {
                continue;
            };
            if !program.native_callback_boundaries.is_empty()
                && let Some((_, callbacks)) = program
                    .native_callback_boundaries
                    .iter()
                    .find(|(id, _)| *id == boundary)
            {
                for cb in callbacks {
                    let inbound_boundary = module
                        .boundary_machine(cb.boundary)
                        .ok_or("native callback lost its inbound boundary")?;
                    let inbound_callable = inbound_boundary
                        .declaration
                        .as_ref()
                        .ok_or("native callback lost its boundary callable")?;
                    let requirement = identities
                        .text(inbound_boundary.identity)
                        .filter(|text| !text.is_empty())
                        .ok_or("native callback lost its requirement identity")?
                        .to_owned();
                    let body = module
                        .machine(cb.body)
                        .and_then(|row| row.declaration.as_ref())
                        .ok_or("native callback lost its checked body declaration")?
                        .clone();
                    let application_index = next_application_index;
                    next_application_index = next_application_index
                        .checked_add(1)
                        .ok_or("too many callback applications")?;
                    new_callback_applications.push(TerminalCallbackApplication {
                        application_index,
                        registrar_machine: machine.id,
                        registrar: operation.id,
                        static_machine_ordinal: cb.static_machine_ordinal,
                        requirement,
                        calling_owner_application: cb.calling_owner_application.clone(),
                        boundary: Some(cb.boundary),
                        published_contract: inbound_callable.source.contract,
                        entry_admitted: true,
                        body,
                    });
                }
                continue;
            }
            match checked.execution {
                CheckedBoundaryExecution::StaticInterruptBeginCompletion
                | CheckedBoundaryExecution::StaticInterruptInstall => {
                    publish_helper_callbacks(
                        program,
                        boundary,
                        machine.id,
                        operation.id,
                        &lookup_by_symbol,
                        &mut next_application_index,
                        &mut new_callback_applications,
                    )?;
                }
                _ => continue,
            }
            if checked.execution != CheckedBoundaryExecution::StaticInterruptInstall {
                continue;
            }
            let Some(site_index) = sites.iter().find_map(|&(owner, op, index)| {
                (owner == machine.id && op == operation.id).then_some(index)
            }) else {
                if program.checking_generic_entry(machine.id) {
                    continue;
                }
                return Err("interrupt installation call lost its retained registrar metadata");
            };
            let source = program
                .installed_interrupts
                .get(site_index)
                .ok_or("interrupt installation call index is out of range")?;
            let (required_service, applied_service) = match &install_service_names {
                Some((required, applied)) => (*required, applied.as_deref()),
                None => {
                    let required = StaticInterruptOperation::Install
                        .required_service_identity()
                        .ok_or("interrupt installation has no declared control service")?;
                    let applied = required
                        .strip_prefix("toolchain::")
                        .map(terminal_psi::core_marker_service_application);
                    let (required, applied) = install_service_names.insert((required, applied));
                    (*required, applied.as_deref())
                }
            };
            let service = module
                .interfaces
                .services
                .iter()
                .find(|row| {
                    let text = identities.text(row.identity);
                    let matches = text == Some(required_service)
                        || applied_service.is_some_and(|expected| text == Some(expected));
                    matches && boundary_decl.published_service_ceiling.contains(&row.id)
                })
                .map(|row| row.id)
                .ok_or("interrupt installation lost its exact core control service")?;
            let registrar_boundary_decl = module
                .boundary_machine(source.registrar_boundary)
                .and_then(|row| row.declaration.as_ref())
                .ok_or("interrupt registrar lost its exact boundary declaration")?;
            let registrar_requirement = identities
                .text(registrar_boundary_decl.source.callable)
                .filter(|text| !text.is_empty())
                .ok_or("interrupt registrar lost its callable identity")?
                .to_owned();
            let sources = match resolved_sources {
                Some(sources) => sources,
                None => {
                    let resolved = typed.symbols.toolchain_source_identities().map_err(
                        |_| "installed interrupt publication lost its toolchain source identities",
                    )?;
                    resolved_sources = Some(resolved);
                    resolved
                }
            };
            let registrar = NominalDeclarationIdentity::new(nominal(
                typed,
                sources,
                source.registrar_template,
                identities,
            )?);
            let registrar_owner = NominalDeclarationIdentity::new(nominal(
                typed,
                sources,
                source.registrar_owner,
                identities,
            )?);
            let slot_declaration =
                NominalDeclarationIdentity::new(identities.intern(&source.slot_declaration));
            let mut callbacks = Vec::with_capacity(source.callbacks.len());
            for cb in &source.callbacks {
                let inbound_boundary = module
                    .boundary_machine(cb.boundary)
                    .ok_or("installed interrupt callback lost its inbound boundary")?;
                let inbound_callable = inbound_boundary
                    .declaration
                    .as_ref()
                    .ok_or("installed interrupt callback lost its boundary callable")?;
                let requirement = identities
                    .text(inbound_boundary.identity)
                    .filter(|text| !text.is_empty())
                    .ok_or("installed interrupt callback lost its requirement identity")?
                    .to_owned();
                let body = module
                    .machine(cb.body)
                    .and_then(|row| row.declaration.as_ref())
                    .ok_or("installed interrupt callback lost its checked body declaration")?
                    .clone();
                let application_index = next_application_index;
                next_application_index = next_application_index
                    .checked_add(1)
                    .ok_or("too many callback applications")?;
                callbacks.push(TerminalCallbackApplication {
                    application_index,
                    registrar_machine: machine.id,
                    registrar: operation.id,
                    static_machine_ordinal: cb.static_machine_ordinal,
                    requirement,
                    calling_owner_application: cb.calling_owner_application.clone(),
                    boundary: Some(cb.boundary),
                    published_contract: inbound_callable.source.contract,
                    entry_admitted: true,
                    body,
                });
            }
            new_registrations.push(TerminalInstalledInterruptRegistration {
                machine: machine.id,
                operation: operation.id,
                installer: boundary,
                service,
                registrar_boundary: source.registrar_boundary,
                registrar,
                registrar_owner,
                registrar_application: source.registrar_application.clone(),
                registrar_declaring_application: source.registrar_declaring_application.clone(),
                registrar_arguments: source.registrar_arguments.clone(),
                registrar_lifetimes: source.registrar_lifetimes.clone(),
                registrar_requirement,
                slot_declaration,
                slot_commitment: source.slot_commitment,
                slot_encoding: source.slot_encoding.clone(),
                callbacks,
            });
        }
    }

    if !new_callback_applications.is_empty() {
        module
            .interfaces
            .callback_applications
            .extend(new_callback_applications);
        if module.interfaces.callback_applications.len() > 1
            && !module
                .interfaces
                .callback_applications
                .is_sorted_by_key(|row| row.application_index)
        {
            module
                .interfaces
                .callback_applications
                .sort_unstable_by_key(|row| row.application_index);
        }
    }
    if !new_registrations.is_empty() {
        module
            .interfaces
            .installed_interrupt_registrations
            .extend(new_registrations);
        if module.interfaces.installed_interrupt_registrations.len() > 1
            && !module
                .interfaces
                .installed_interrupt_registrations
                .is_sorted_by_key(|row| (row.machine, row.operation))
        {
            module
                .interfaces
                .installed_interrupt_registrations
                .sort_unstable_by_key(|row| (row.machine, row.operation));
        }
    }
    Ok(())
}

fn publish_helper_callbacks<'a>(
    program: &crate::read::Program<'_>,
    boundary: BoundaryMachineId,
    registrar_machine: MachineId,
    registrar: OperationId,
    lookup_by_symbol: &dyn Fn(SymbolHandle) -> Option<&'a CheckedMachineDeclaration>,
    next_application_index: &mut u32,
    out: &mut Vec<TerminalCallbackApplication>,
) -> Result<(), &'static str> {
    let typed = program.typed;
    let source = program
        .boundaries
        .rows
        .get(boundary)
        .ok_or("static interrupt boundary lost its source row")?;
    let Some(instantiation) = typed.machine_instantiation(source.source)? else {
        return Err("static interrupt boundary has no closed static application");
    };
    let bindings = typed
        .expression_table
        .static_machine_application_bindings(instantiation.binding_application());
    let callable_parameters = typed
        .machine_by_symbol(source.source)
        .and_then(|_| typed.machine_specialization(source.source))
        .and_then(|row| typed.machine_by_symbol(row.template))
        .map(|template| typed.machine_callable_parameters(template));
    let mut static_machine_ordinal = 0u32;
    for binding in bindings {
        let StaticMachineBindingValue::Machine(selected) = &binding.value else {
            continue;
        };
        let ordinal = static_machine_ordinal;
        static_machine_ordinal = static_machine_ordinal
            .checked_add(1)
            .ok_or("static interrupt helper ordinal overflow")?;
        let Some(parameter) = callable_parameters.as_deref().and_then(|params| {
            params
                .iter()
                .find(|param| param.symbol == binding.parameter)
        }) else {
            continue;
        };
        let crate::source_state::data::TypeParameterKind::Machine { contract } = &parameter.kind
        else {
            continue;
        };
        let MachineParameterContract::Nominal {
            receiving_trait,
            trait_definition,
            requirement,
            ..
        } = contract
        else {
            // Pure predicate machine parameters (such as `machine Valid`) are
            // logical predicates, not nominal callback helpers.
            continue;
        };
        let declaring_trait = typed
            .trait_definition_by_symbol(*trait_definition)
            .ok_or("static interrupt helper lost its declaring trait")?;
        let required_sig = typed
            .trait_machine_signature_by_symbol(declaring_trait, *requirement)
            .ok_or("static interrupt helper lost its declared requirement")?;
        let requirement_identity =
            typed.trait_requirement_callable_identity_text(declaring_trait, required_sig);
        let owner_symbol = if receiving_trait.is_valid() {
            *receiving_trait
        } else {
            *trait_definition
        };
        let owner_trait = typed
            .trait_definition_by_symbol(owner_symbol)
            .ok_or("static interrupt helper lost its receiving trait")?;
        let calling_owner_application = if owner_trait.type_parameters.is_empty()
            && owner_trait.lifetime_parameters.is_empty()
        {
            AppliedTraitScope::abstract_scope(owner_trait)
                .portable_application_identity(typed)
                .and_then(|id| typed.type_identity_text(id))
                .filter(|text| !text.is_empty())
        } else {
            None
        }
        .or_else(|| {
            typed
                .normalized_hermetic_symbol_identity(owner_trait.symbol)
                .ok()
        })
        .filter(|text| !text.is_empty())
        .ok_or("static interrupt helper lost its owner application identity")?;
        let selected_machine = typed
            .machine_by_own_or_state_symbol(selected.symbol)
            .ok_or("static interrupt helper has no selected machine declaration")?;
        let body = lookup_by_symbol(selected_machine.symbol)
            .ok_or("static interrupt helper lost its checked machine declaration")?
            .clone();
        let application_index = *next_application_index;
        *next_application_index = next_application_index
            .checked_add(1)
            .ok_or("too many callback applications")?;
        out.push(TerminalCallbackApplication {
            application_index,
            registrar_machine,
            registrar,
            static_machine_ordinal: ordinal,
            requirement: requirement_identity,
            calling_owner_application,
            boundary: None,
            published_contract: body.contract,
            entry_admitted: false,
            body,
        });
    }
    Ok(())
}
