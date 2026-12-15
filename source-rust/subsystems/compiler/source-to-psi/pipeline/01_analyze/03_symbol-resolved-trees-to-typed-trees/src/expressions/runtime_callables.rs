//! Retain runtime callable contracts and bind calls to their evaluated operands.
//!
//! Copies can substitute types while keeping the same formal symbols, so reuse
//! rows by the resolved contract handle. Reserve each row before lowering its
//! children so recursive references can resolve.

use crate::source_resolved as resolved;
use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) struct PendingContractSignature<'a> {
    handle: typed::callable_values::RuntimeCallableContractHandle,
    signature: &'a resolved::signature::StateSignature,
    lexical_owner: symbols::SymbolHandle,
}

/// Reserve runtime callable contract handles before declarations reference them.
/// Signatures are lowered after cohort domain definitions are registered so
/// parameter domain membership contracts match across package cohorts.
pub(crate) fn reserve_contracts<'a>(
    lowerer: &mut crate::lowerer::Lowerer<'a>,
) -> Result<Vec<PendingContractSignature<'a>>, Diagnostic> {
    let mut pending = Vec::new();
    let tables = &mut lowerer.typed_trees.tables;
    tables
        .runtime_callable_lowering
        .rebuild_source_rows(&tables.runtime_callable_contracts)
        .map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
    for (source, row) in lowerer
        .source_trees
        .tables
        .declarations
        .runtime_callable_contracts
        .iter()
    {
        let coordinate = (source.arena_index(), source.generation());
        if let Some(handle) = lowerer
            .typed_trees
            .runtime_callable_lowering
            .get(source.arena_index())
        {
            if lowerer
                .typed_trees
                .runtime_callable_contracts
                .get(handle)
                .resolved_source
                != Some(coordinate)
            {
                return Err(Diagnostic::error(
                    "runtime callable contract has stale source ownership",
                )
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
            }
            continue;
        }
        let handle = lowerer.typed_trees.runtime_callable_contracts.insert(
            typed::callable_values::RuntimeCallableContract {
                signature: typed::signature::StateSignature {
                    symbol: row.signature.symbol,
                    ..Default::default()
                },
                lexical_owner: row.lexical_owner,
                resolved_source: Some(coordinate),
            },
        );
        lowerer
            .typed_trees
            .runtime_callable_lowering
            .retain(source.arena_index(), handle)
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            })?;
        pending.push(PendingContractSignature {
            handle,
            signature: &row.signature,
            lexical_owner: row.lexical_owner,
        });
    }
    Ok(pending)
}

pub(crate) fn finish_contract_signatures<'a>(
    lowerer: &mut crate::lowerer::Lowerer<'a>,
    pending: Vec<PendingContractSignature<'a>>,
) -> Result<(), Diagnostic> {
    for entry in pending {
        let signature = lowerer.with_source_owner(entry.lexical_owner, |lowerer| {
            crate::signatures::callable_signature::lower_state_signature(lowerer, entry.signature)
        })?;
        lowerer
            .typed_trees
            .runtime_callable_contracts
            .get_mut(entry.handle)
            .signature = signature;
    }
    Ok(())
}

/// A machine body may name a requirement before the trait declaration has
/// been typed. Bind its callable row to the actual signature, not a second
/// declaration with the same parameter types.
pub(crate) fn finish_requirement_types(program: &mut typed::TypedTrees) -> Result<(), Diagnostic> {
    while let Some(handle) = program.runtime_callable_lowering.next_pending_requirement() {
        let retained = program.runtime_callable_contracts.get(handle);
        let (owner, signature) = program
            .trait_machine_signature(retained.signature.symbol)
            .filter(|(owner, _)| owner.symbol == retained.lexical_owner)
            .ok_or_else(|| {
                Diagnostic::error("a named callable type has no retained trait requirement")
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            })?;
        let const_only_trait = program
            .trait_type_parameters(owner)
            .iter()
            .all(|parameter| {
                matches!(
                    parameter.kind,
                    typed::data::TypeParameterKind::Const { .. }
                        | typed::data::TypeParameterKind::Value { .. }
                )
            });
        if !owner.lifetime_parameters.is_empty()
            || (!owner.type_parameters.is_empty() && !const_only_trait)
        {
            return Err(Diagnostic::error(
                "a runtime requirement type needs a closed trait application",
            )
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            .with_source_span(
                program
                    .symbols
                    .symbol_provenance_source_span(signature.symbol)
                    .unwrap_or_default(),
            ));
        }
        let signature = signature.clone();
        program.runtime_callable_contracts.get_mut(handle).signature = signature;
    }
    while let Some((handle, trait_symbol, trait_arguments)) = program
        .runtime_callable_lowering
        .next_pending_applied_requirement()
    {
        let requirement_symbol = program
            .runtime_callable_contracts
            .get(handle)
            .signature
            .symbol;
        let requests = {
            let Some(trait_definition) = program.trait_definition_by_symbol(trait_symbol) else {
                return Err(Diagnostic::error(
                    "an applied requirement binding lost its trait declaration",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid));
            };
            let Some(scope) = typed::trait_definition::AppliedTraitScope::new(
                program,
                trait_definition,
                typed::trait_definition::TraitApplicationArguments {
                    lexical_owner: trait_symbol,
                    enclosing_data_applications: &[],
                    arguments: &trait_arguments,
                    lifetimes: &[],
                },
            ) else {
                return Err(Diagnostic::error(
                    "an applied requirement binding needs its complete trait arguments",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid));
            };
            program.applied_callable_signature_requests(vec![scope])
        };
        requests.apply(program).map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        })?;
        let signature = {
            let trait_definition = program
                .trait_definition_by_symbol(trait_symbol)
                .expect("trait definition remains present");
            let scope = typed::trait_definition::AppliedTraitScope::new(
                program,
                trait_definition,
                typed::trait_definition::TraitApplicationArguments {
                    lexical_owner: trait_symbol,
                    enclosing_data_applications: &[],
                    arguments: &trait_arguments,
                    lifetimes: &[],
                },
            )
            .expect("trait application scope remains valid");
            program
                .applied_callable_signature(&scope, requirement_symbol)
                .or_else(|| {
                    program
                        .trait_machine_signature(requirement_symbol)
                        .map(|(_, signature)| signature)
                })
                .cloned()
                .ok_or_else(|| {
                    Diagnostic::error(
                        "an applied requirement binding lost its requirement signature",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                })?
        };
        program.runtime_callable_contracts.get_mut(handle).signature = signature;
    }
    Ok(())
}

pub(crate) fn lower_contract_reference(
    program: &typed::TypedTrees,
    source: resolved::callable_values::RuntimeCallableContractHandle,
) -> Result<typed::callable_values::RuntimeCallableContractHandle, Diagnostic> {
    let coordinate = (source.arena_index(), source.generation());
    let handle = program
        .runtime_callable_lowering
        .get(source.arena_index())
        .ok_or_else(|| {
            Diagnostic::error("runtime callable type lost its declaration-owned contract")
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
    if !program.runtime_callable_contracts.is_valid(handle)
        || program
            .runtime_callable_contracts
            .get(handle)
            .resolved_source
            != Some(coordinate)
    {
        return Err(
            Diagnostic::error("runtime callable type has stale declaration ownership")
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect),
        );
    }
    Ok(handle)
}

/// A value binding owns a call even when its name also denotes a builtin or a
/// global machine. Non-callable values still take this route and reject by type.
pub(crate) fn callee_is_value(
    program: Option<&resolved::SymbolResolvedTrees>,
    expressions: &resolved::expression::ExpressionTable,
    callee: resolved::expression::ExpressionHandle,
) -> bool {
    program.is_some_and(|program| {
        crate::expressions::expression::table::member_binding::callee_is_value(
            program,
            expressions,
            callee,
        )
    })
}

enum NamedValueSource<'a> {
    Implementation(&'a typed::trait_definition::Conformance),
    AppliedImplementation {
        conformance: &'a typed::trait_definition::Conformance,
        member: symbols::SymbolHandle,
        arguments: &'a [typed::expression::StaticMachineArgument],
        lifetime_arguments: &'a [typed::name::Identifier],
    },
    Machine(symbols::SymbolHandle),
}

fn named_implementation_source<'a>(
    program: &'a typed::TypedTrees,
    path: &typed::expression::TableNamePath,
) -> Result<Option<&'a typed::trait_definition::Conformance>, &'static str> {
    let nodes = program.symbols.symbols().nodes();
    if !path.head_symbol.is_valid() {
        return Ok(None);
    }
    if !nodes.is_valid(path.head_symbol) {
        return Err("named member has a stale selected root");
    }
    match program.symbols.get(path.head_symbol).kind {
        symbols::SymbolKind::Conformance => program
            .conformance_by_symbol(path.head_symbol)
            .map(Some)
            .ok_or("named member lost its selected implementation"),
        symbols::SymbolKind::Module => {
            let members = program
                .expression_table
                .name_path_member_symbols(path.member_symbols);
            if members.len() != path.members.count() as usize
                || members.last().copied() != Some(path.symbol)
                || members
                    .iter()
                    .any(|symbol| symbol.is_valid() && !nodes.is_valid(*symbol))
            {
                return Err("named member has stale or mismatched path selections");
            }
            let Some(namespace_position) = members.len().checked_sub(2) else {
                return Ok(None);
            };
            let namespace = members[namespace_position];
            if !namespace.is_valid()
                || program.symbols.get(namespace).kind != symbols::SymbolKind::Conformance
            {
                return Ok(None);
            }
            let mut current = namespace;
            for position in (0..=namespace_position).rev() {
                if !nodes.is_valid(current) || members[position] != current {
                    return Err("named member differs from its exact namespace path");
                }
                if current == path.head_symbol {
                    if members[..position].iter().any(|symbol| symbol.is_valid()) {
                        return Err("named member changed its selected namespace root");
                    }
                    return program
                        .conformance_by_symbol(namespace)
                        .map(Some)
                        .ok_or("named member lost its selected implementation");
                }
                current = program.symbols.namespace_parent(current);
            }
            Err("named member is not within its selected namespace root")
        }
        _ => Ok(None),
    }
}

fn named_value_source<'a>(
    program: &'a typed::TypedTrees,
    path: &typed::expression::TableNamePath,
) -> Result<Option<NamedValueSource<'a>>, &'static str> {
    if let Some(conformance) = named_implementation_source(program, path)? {
        return Ok(Some(NamedValueSource::Implementation(conformance)));
    }
    let nodes = program.symbols.symbols().nodes();
    if path.static_application.is_valid() {
        let Some(applied) = program
            .expression_table
            .static_member(path.static_application)
        else {
            return Err("applied named machine value lost its static application");
        };
        if let Some(app) = applied.application.as_deref()
            && app.member.is_valid()
        {
            if nodes.is_valid(applied.symbol)
                && program.symbols.get(applied.symbol).kind == symbols::SymbolKind::Conformance
                && let Some(conformance) = program.conformance_by_symbol(applied.symbol)
                && let Some(member_arg) = program.expression_table.static_member(app.member)
            {
                return Ok(Some(NamedValueSource::AppliedImplementation {
                    conformance,
                    member: member_arg.symbol,
                    arguments: &app.arguments,
                    lifetime_arguments: &app.lifetime_arguments,
                }));
            }
            return Ok(None);
        }
        return Ok((nodes.is_valid(applied.symbol)
            && matches!(
                program.symbols.get(applied.symbol).kind,
                symbols::SymbolKind::Machine | symbols::SymbolKind::State
            ))
        .then_some(NamedValueSource::Machine(applied.symbol)));
    }
    Ok((nodes.is_valid(path.symbol)
        && matches!(
            program.symbols.get(path.symbol).kind,
            symbols::SymbolKind::Machine | symbols::SymbolKind::State
        ))
    .then_some(NamedValueSource::Machine(path.symbol)))
}

/// Named code needs a callable destination to construct its descriptor. A
/// name that already holds a value needs no such construction or signature
/// query; its receiving checks belong to the lowered call.
pub(crate) fn named_value_needs_destination(
    program: &typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
) -> bool {
    program.expression_table.expression_is_valid(value)
        && match program.expression_table.expression(value) {
            typed::expression::ExpressionNode::Name(path) => {
                named_value_source(program, path).is_ok_and(|source| source.is_some())
                    || (path.symbol.is_valid()
                        && program.symbols.symbols().nodes().is_valid(path.symbol)
                        && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Const
                        && program.const_declaration_by_symbol(path.symbol).is_some()
                        && program
                            .named_bound_callable_selection(path.symbol)
                            .is_ok_and(|selected| selected.is_some()))
            }
            typed::expression::ExpressionNode::MachineValue(_) => true,
            _ => false,
        }
}

/// A non-callable still has a carrier for static record schema checks.
/// Only an actual callable may supply a contract, and that row must be live.
#[derive(Debug)]
struct RuntimeCarrier {
    type_reference: typed::types::TypeReferenceHandle,
    contract: typed::callable_values::RuntimeCallableContractHandle,
}

fn peel_runtime_callee_contract(
    program: &typed::TypedTrees,
    reference: typed::types::TypeReferenceHandle,
) -> Result<RuntimeCarrier, Diagnostic> {
    let type_reference = typed::operator::unconstrained_type_reference(program, reference)
        .ok_or_else(|| {
            Diagnostic::error("runtime call callee has an unresolved or cyclic value type")
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        })?;
    let contract = match program.type_reference_table.type_reference(type_reference) {
        typed::types::TypeReferenceNode::Callable { contract } => {
            if !program.runtime_callable_contracts.is_valid(*contract) {
                return Err(Diagnostic::error(
                    "runtime call callee lost its retained structural signature",
                )
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
            }
            *contract
        }
        _ => typed::callable_values::RuntimeCallableContractHandle::invalid(),
    };
    Ok(RuntimeCarrier {
        type_reference,
        contract,
    })
}

/// Reject placing a boundary-slot static implementation view into a runtime
/// value, local, or runtime record (`conformances.md#boundary-slots-as-static-implementations`).
fn reject_runtime_boundary_slot_view(
    program: &typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    carrier: &RuntimeCarrier,
    lexical_owner: symbols::SymbolHandle,
) -> Result<(), Diagnostic> {
    if !program.expression_table.expression_is_valid(value) {
        return Ok(());
    }
    // A `const` initializer is evaluated statically, never materialized at run time.
    if lexical_owner.is_valid()
        && program.symbols.symbols().nodes().is_valid(lexical_owner)
        && program.symbols.get(lexical_owner).kind == symbols::SymbolKind::Const
    {
        return Ok(());
    }
    let typed::expression::ExpressionNode::Name(path) = program.expression_table.expression(value)
    else {
        return Ok(());
    };
    if !carrier.contract.is_valid()
        && program
            .static_record_schema(carrier.type_reference, lexical_owner)
            .is_none()
    {
        return Ok(());
    }
    let boundary_slot_for = |symbol: symbols::SymbolHandle| {
        if !symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        match program.symbols.get(symbol).kind {
            symbols::SymbolKind::Trait => program
                .trait_definition_by_symbol(symbol)
                .is_some_and(|definition| definition.is_boundary)
                .then_some(symbol),
            symbols::SymbolKind::Const => program
                .const_declaration_by_symbol(symbol)
                .and_then(|_| program.named_record_selection(symbol).ok())
                .and_then(|selected| selected.target.boundary_slot()),
            _ => None,
        }
    };
    let slot = boundary_slot_for(path.symbol).or_else(|| {
        (path.head_symbol != path.symbol)
            .then(|| boundary_slot_for(path.head_symbol))
            .flatten()
    });
    if let Some(slot) = slot {
        return Err(Diagnostic::error(format!(
            "cannot use boundary-slot view `{}` as a runtime value; write a local proxy machine that calls it instead",
            program.symbols.name(slot),
        ))
        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        .with_source_span(program.expression_table.source_span(value)));
    }
    Ok(())
}

/// Expected callable types select code once, before ordinary flow checking.
/// Other callable values keep their descriptor and are checked as assignments.
pub(crate) fn prepare_named_value(
    program: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    destination: typed::types::TypeReferenceHandle,
    lexical_owner: symbols::SymbolHandle,
) -> Result<bool, Diagnostic> {
    let carrier = peel_runtime_callee_contract(program, destination)?;
    reject_runtime_boundary_slot_view(program, value, &carrier, lexical_owner)?;
    if !carrier.contract.is_valid() {
        return Ok(false);
    }
    prepare_named_value_for_contract(program, value, destination, lexical_owner, carrier.contract)
}

fn prepare_named_value_for_contract(
    program: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    destination: typed::types::TypeReferenceHandle,
    lexical_owner: symbols::SymbolHandle,
    contract: typed::callable_values::RuntimeCallableContractHandle,
) -> Result<bool, Diagnostic> {
    use typed::expression::{ExpressionNode, StaticMachineArgument};
    let expected = program.runtime_callable_contract(contract).signature.symbol;
    let path = match program.expression_table.expression(value) {
        ExpressionNode::MachineValue(bound) => {
            if bound.requirement != expected && program.trait_machine_signature(expected).is_some()
            {
                return Err(Diagnostic::error(
                    "a named callable type requires a selection bound to that exact requirement",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value)));
            }
            // Widening a bound selection to a structural callable type (or passing
            // it to the same nominal requirement) updates the destination type
            // while keeping its exact `(machine, requirement)` route intact.
            if let ExpressionNode::MachineValue(bound) =
                program.expression_table.expression_mut(value)
            {
                bound.type_reference = destination;
            }
            program
                .expression_table
                .set_construction_required_type_reference(value, destination);
            return Ok(true);
        }
        ExpressionNode::Name(path) => *path,
        _ => return Ok(false),
    };
    if path.symbol.is_valid()
        && program.symbols.symbols().nodes().is_valid(path.symbol)
        && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Const
        && program.const_declaration_by_symbol(path.symbol).is_some()
        && let Some(mut bound) = program
            .named_bound_callable_selection(path.symbol)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value))
            })?
    {
        if bound.requirement != expected && program.trait_machine_signature(expected).is_some() {
            return Err(Diagnostic::error(
                "a named callable type requires a selection bound to that exact requirement",
            )
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            .with_source_span(program.expression_table.source_span(value)));
        }
        bound.type_reference = destination;
        *program.expression_table.expression_mut(value) =
            ExpressionNode::MachineValue(Box::new(bound));
        program
            .expression_table
            .set_construction_required_type_reference(value, destination);
        return Ok(true);
    }
    let source = named_value_source(program, &path).map_err(|reason| {
        Diagnostic::error(format!(
            "named machine value has no exact implementation requirement: {reason}"
        ))
        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        .with_source_span(program.expression_table.source_span(value))
    })?;
    let (selected, conformance, requirement) = match source {
        Some(NamedValueSource::Implementation(conformance)) => {
            let row = if let Some(machine) = program.machine_by_own_or_state_symbol(path.symbol) {
                let mut rows = conformance
                    .rows
                    .iter()
                    .filter(|row| row.realization_machine == machine.symbol);
                let row = rows.next().ok_or_else(|| {
                    Diagnostic::error(
                        "named machine value lost its exact implementation requirement row",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value))
                })?;
                if rows.next().is_some() {
                    return Err(Diagnostic::error(
                        "named machine value has ambiguous implementation requirement rows",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value)));
                }
                row
            } else {
                // The selected public member may be a closed requirement of
                // this map's applied trait. Its symbol is not the authored
                // requirement stored on the row. Reuse the ordinary named
                // call owner to authenticate the complete application before
                // retaining that row's separate executable realization.
                program
                    .named_conformance_member(conformance.symbol, path.symbol)
                    .map_err(|reason| {
                        Diagnostic::error(format!(
                            "named machine value has no exact implementation requirement: {reason}"
                        ))
                        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                        .with_source_span(program.expression_table.source_span(value))
                    })?
                    .ok_or_else(|| {
                        Diagnostic::error("named machine value lost its selected implementation")
                            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                            .with_source_span(program.expression_table.source_span(value))
                    })?
                    .1
            };
            (row.realization_machine, conformance.symbol, row.requirement)
        }
        Some(NamedValueSource::AppliedImplementation {
            conformance,
            member,
            arguments,
            lifetime_arguments,
        }) => {
            let references = if arguments.is_empty() {
                Vec::new()
            } else {
                arguments
                    .iter()
                    .map(|argument| {
                        if program
                            .type_reference_table
                            .contains_type_reference(argument.type_reference)
                        {
                            Ok(argument.type_reference)
                        } else {
                            Err(Diagnostic::error(
                                "applied named machine value argument has no retained type reference",
                            )
                            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                            .with_source_span(program.expression_table.source_span(value)))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            let scope = typed::trait_definition::AppliedTraitScope::from_conformance_application(
                program,
                conformance,
                typed::trait_definition::TraitApplicationArguments {
                    lexical_owner,
                    enclosing_data_applications: &[],
                    arguments: &references,
                    lifetimes: lifetime_arguments,
                },
            )
            .ok_or_else(|| {
                Diagnostic::error(
                    "named machine value has no exact implementation requirement: applied conformance lost its trait scope",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value))
            })?;
            let row = if let Some(machine) = program.machine_by_own_or_state_symbol(member) {
                let mut rows = conformance
                    .rows
                    .iter()
                    .filter(|row| row.realization_machine == machine.symbol);
                let row = rows.next().ok_or_else(|| {
                    Diagnostic::error(
                        "named machine value lost its exact implementation requirement row",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value))
                })?;
                if rows.next().is_some() {
                    return Err(Diagnostic::error(
                        "named machine value has ambiguous implementation requirement rows",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value)));
                }
                row
            } else {
                program
                    .named_conformance_member_at(conformance.symbol, member, Some(scope))
                    .map_err(|reason| {
                        Diagnostic::error(format!(
                            "named machine value has no exact implementation requirement: {reason}"
                        ))
                        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                        .with_source_span(program.expression_table.source_span(value))
                    })?
                    .ok_or_else(|| {
                        Diagnostic::error("named machine value lost its selected implementation")
                            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                            .with_source_span(program.expression_table.source_span(value))
                    })?
                    .1
            };
            (row.realization_machine, conformance.symbol, row.requirement)
        }
        Some(NamedValueSource::Machine(symbol)) => (
            symbol,
            symbols::SymbolHandle::invalid(),
            symbols::SymbolHandle::invalid(),
        ),
        None => return Ok(false),
    };
    let machine = program
        .machine_by_own_or_state_symbol(selected)
        .ok_or_else(|| {
            Diagnostic::error("named machine value has no selected executable declaration")
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value))
        })?;
    let entry = program.machine_states(machine).first().ok_or_else(|| {
        Diagnostic::error("named machine value has no selected entry state")
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            .with_source_span(program.expression_table.source_span(value))
    })?;
    if machine.supply_mode.is_boundary_declaration() {
        return Err(Diagnostic::error("a local machine value requires a local machine; use a proxy for a boundary requirement")
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            .with_source_span(program.expression_table.source_span(value)));
    }
    let authored = if path.static_application.is_valid() {
        program
            .expression_table
            .static_member(path.static_application)
            .ok_or_else(|| {
                Diagnostic::error("applied named machine value lost its static application")
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value))
            })?
            .application
            .as_deref()
    } else {
        None
    };
    let static_argument_count = authored.map_or(0, |application| application.arguments.len());
    let family = if program
        .runtime_callable_contract(contract)
        .signature
        .type_parameters
        .is_empty()
    {
        None
    } else {
        program.finite_callable_family(contract).map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value))
        })?
    };
    let family_parameters = family
        .as_ref()
        .map_or(&[][..], |family| family.parameters.as_slice());
    let parameter_count = program.machine_callable_parameter_count(machine);
    if parameter_count.checked_sub(static_argument_count) != Some(family_parameters.len()) {
        return Err(Diagnostic::error(
            "runtime machine value requires every static argument closed before construction",
        )
        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        .with_source_span(program.expression_table.source_span(value)));
    }
    if !family_parameters.is_empty() {
        let declared = program.machine_type_parameters(machine);
        for (family_index, family_parameter) in family_parameters.iter().enumerate() {
            // Remaining slots beyond the declared rows are implementation evidence.
            let parameter = declared.get(static_argument_count + family_index);
            let (machine_is_const, machine_type) = match parameter.map(|parameter| &parameter.kind)
            {
                Some(typed::data::TypeParameterKind::Const { type_reference }) => {
                    (true, *type_reference)
                }
                Some(typed::data::TypeParameterKind::Value { type_reference }) => {
                    (false, *type_reference)
                }
                _ => {
                    return Err(Diagnostic::error(
                        "finite-family machine value requires matching value or `const` parameters",
                    )
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(value)));
                }
            };
            if machine_is_const && !family_parameter.is_const {
                return Err(Diagnostic::error(
                    "a `const`-only machine cannot satisfy a runtime-capable finite value family",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value)));
            }
            if program.finite_family_carrier(machine_type) != Some(family_parameter.carrier) {
                return Err(Diagnostic::error(
                    "machine value parameter type does not match the callable signature",
                )
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value)));
            }
        }
    }
    let (conformance, requirement, requirement_binding) = if !conformance.is_valid() {
        if let Some((origin, row)) = program.owned_conformance_realization(machine.symbol) {
            (origin.symbol, row.requirement, None)
        } else if let Some([edge]) = program.machine_trait_conformances(machine).as_array()
            && edge.requirement_symbol.is_valid()
        {
            let trait_arguments = if edge.arguments.is_empty() {
                Vec::new()
            } else {
                program
                    .type_reference_table
                    .type_reference_handles(edge.arguments)
                    .to_vec()
            };
            let declaring_trait_symbol = program
                .trait_machine_signature(edge.requirement_symbol)
                .map_or(edge.symbol, |(owner, _)| owner.symbol);
            (
                symbols::SymbolHandle::invalid(),
                edge.requirement_symbol,
                Some(Box::new(
                    typed::callable_values::ExplicitRequirementBinding {
                        trait_symbol: edge.symbol,
                        declaring_trait_symbol,
                        trait_arguments,
                        requirement_symbol: edge.requirement_symbol,
                    },
                )),
            )
        } else {
            (conformance, requirement, None)
        }
    } else {
        (conformance, requirement, None)
    };
    if requirement != expected && program.trait_machine_signature(expected).is_some() {
        return Err(Diagnostic::error(
            "a named callable type requires a selection bound to that exact requirement",
        )
        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        .with_source_span(program.expression_table.source_span(value)));
    }
    let selected = StaticMachineArgument {
        path: program
            .expression_table
            .name_path_members(path.members)
            .into(),
        symbol: entry.symbol,
        requirement_binding: requirement_binding.clone(),
        ..Default::default()
    };
    let target = machine.symbol;
    let target_name = machine.name.clone();
    // The names borrow both the declaration and the source expression. Own
    // only the paired bindings before appending to the expression table.
    let lifetime_arguments =
        authored.map_or(&[][..], |application| &application.lifetime_arguments);
    let lifetime_bindings = machine
        .lifetime_parameters
        .iter()
        .zip(lifetime_arguments)
        .map(
            |(parameter, argument)| typed::static_applications::StaticMachineLifetimeBinding {
                parameter: parameter.clone(),
                argument: argument.clone(),
            },
        )
        .collect::<Vec<_>>();
    let application = program.expression_table.retain_named_machine_application(
        path.static_application,
        lexical_owner,
        target,
        target_name,
        lifetime_bindings.into_iter(),
    );
    let mut first_late_segment = None;
    let mut extra_late_segments = Vec::new();
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(value)
    {
        if program
            .authored_declaration_selections()
            .get(occurrence)
            .is_some_and(|selection| {
                selection.kind()
                    == crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticPathSegment
                    && selection.target()
                        == crate::declaration_selection::AuthoredDeclarationSelectionTarget::LateBound(
                            crate::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedStaticPathSegment,
                        )
            })
        {
            if first_late_segment.is_none() {
                first_late_segment = Some(occurrence);
            } else {
                extra_late_segments.push(occurrence);
            }
        }
    }
    for occurrence in first_late_segment.into_iter().chain(extra_late_segments) {
        program
            .finalize_late_bound_authored_declaration_selection(
                occurrence,
                crate::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedStaticPathSegment,
                target,
            )
            .map_err(|reason| {
                Diagnostic::error(format!(
                    "internal compiler error: failed to record static path selection for named machine value: {reason:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(program.expression_table.source_span(value))
            })?;
    }
    *program.expression_table.expression_mut(value) =
        ExpressionNode::MachineValue(Box::new(typed::callable_values::MachineValue {
            type_reference: destination,
            selected,
            application,
            conformance,
            requirement,
            requirement_binding,
        }));
    program
        .expression_table
        .set_construction_required_type_reference(value, destination);
    Ok(true)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallOwner {
    State {
        machine: symbols::SymbolHandle,
        state: symbols::SymbolHandle,
    },
    Declaration {
        owner: symbols::SymbolHandle,
    },
    Signature {
        owner: symbols::SymbolHandle,
        lexical_owner: symbols::SymbolHandle,
        parameters: arena::HandleSpan<typed::signature::StateParameter>,
        result: typed::types::TypeReferenceHandle,
        type_parameters: arena::HandleSpan<typed::data::TypeParameter>,
        trait_scope: Option<typed::trait_definition::RetainedTraitScope>,
        contract: Option<typed::callable_values::RuntimeCallableContractHandle>,
    },
}

impl Default for CallOwner {
    fn default() -> Self {
        Self::Declaration {
            owner: symbols::SymbolHandle::invalid(),
        }
    }
}

impl CallOwner {
    fn symbol(self) -> symbols::SymbolHandle {
        match self {
            Self::State { machine, .. } => machine,
            Self::Declaration { owner } | Self::Signature { owner, .. } => owner,
        }
    }

    fn result_type(
        self,
        program: &typed::TypedTrees,
        expression: typed::expression::ExpressionHandle,
    ) -> Result<Option<typed::types::TypeReferenceHandle>, Diagnostic> {
        let (parameters, result, state_scope) = match self {
            Self::State { state, .. } => {
                let state = program.state_by_symbol(state).ok_or_else(|| {
                    Diagnostic::error("callable source scope lost its exact state")
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
                })?;
                (
                    program.state_parameters(state),
                    state.return_type,
                    Some(state),
                )
            }
            Self::Signature {
                parameters, result, ..
            } => (
                program.state_parameters.span(parameters).ok_or_else(|| {
                    Diagnostic::error("callable source scope lost its formal telescope")
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
                })?,
                result,
                None,
            ),
            Self::Declaration { .. } => (arena::RootRows::default(), Default::default(), None),
        };
        crate::types::typing_queries::scoped_expression_type_reference(
            program,
            parameters,
            result,
            expression,
            state_scope,
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallUse {
    Expression(typed::expression::ExpressionHandle),
    Statement(typed::statement::StatementHandle),
}

/// Each association is authenticated by the exact handle supplied by its arena.
/// The immutable inventory owns these rows for one complete program walk.
struct ArenaAssociations<Node, Row> {
    rows: Vec<(arena::Handle<Node>, Row)>,
}
impl<Node, Row> Default for ArenaAssociations<Node, Row> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}
impl<Node, Row: Default> ArenaAssociations<Node, Row> {
    fn prepare(handles: impl Iterator<Item = arena::Handle<Node>>) -> Self {
        let mut rows = Self {
            rows: Vec::with_capacity(handles.size_hint().0),
        };
        for handle in handles {
            rows.retain(handle, Row::default());
        }
        rows
    }
    fn retain(&mut self, handle: arena::Handle<Node>, row: Row) {
        let slot = handle.arena_index() as usize;
        self.rows
            .resize_with(self.rows.len().max(slot + 1), Default::default);
        self.rows[slot] = (handle, row);
    }
    fn get(&self, handle: arena::Handle<Node>) -> Option<&Row> {
        let (actual, row) = self.rows.get(handle.arena_index() as usize)?;
        (handle.is_valid() && *actual == handle).then_some(row)
    }
    fn get_mut(&mut self, handle: arena::Handle<Node>) -> Option<&mut Row> {
        let (actual, row) = self.rows.get_mut(handle.arena_index() as usize)?;
        (handle.is_valid() && *actual == handle).then_some(row)
    }
}

/// Inline-first list of scope indices; avoids heap allocation for the common
/// 0- or 1-scope case across all expressions and type references.
struct ScopeList {
    first: usize,
    // Keep rare multi-scope overflow behind a thin pointer so each entry stays 16 bytes.
    #[allow(clippy::box_collection)]
    extra: Option<Box<Vec<usize>>>,
}

impl Default for ScopeList {
    fn default() -> Self {
        Self {
            first: usize::MAX,
            extra: None,
        }
    }
}

impl ScopeList {
    fn push(&mut self, scope: usize) {
        if self.first == usize::MAX {
            self.first = scope;
        } else {
            self.extra
                .get_or_insert_with(|| Box::new(Vec::with_capacity(2)))
                .push(scope);
        }
    }

    fn parts(&self) -> (Option<usize>, &[usize]) {
        let first = (self.first != usize::MAX).then_some(self.first);
        let rest = self.extra.as_deref().map_or(&[][..], Vec::as_slice);
        (first, rest)
    }

    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        let (first, rest) = self.parts();
        first.into_iter().chain(rest.iter().copied())
    }
}

const VISITED_SCOPE_MAX_DENSE_WORDS: usize = 1024;
const VISITED_SCOPE_SPARSE_INITIAL_SLOTS: usize = 16;

#[derive(Default)]
struct VisitedScopeOverflow {
    dense_words: Vec<u64>,
    sparse_slots: Vec<usize>,
    sparse_len: usize,
}

impl VisitedScopeOverflow {
    fn scope_hash(scope: usize) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(scope) as usize
    }

    fn grow_sparse_slots(&mut self, new_capacity: usize) {
        let mut rebuilt = vec![usize::MAX; new_capacity];
        let mask = new_capacity - 1;
        for &existing in &self.sparse_slots {
            if existing != usize::MAX {
                let mut slot_index = Self::scope_hash(existing) & mask;
                while rebuilt[slot_index] != usize::MAX {
                    slot_index = (slot_index + 1) & mask;
                }
                rebuilt[slot_index] = existing;
            }
        }
        self.sparse_slots = rebuilt;
    }

    fn insert(&mut self, scope: usize) -> bool {
        let word_index = scope >> 6;
        if word_index < VISITED_SCOPE_MAX_DENSE_WORDS {
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let bit_mask = 1u64 << (scope & 63);
            if (self.dense_words[word_index] & bit_mask) != 0 {
                return false;
            }
            self.dense_words[word_index] |= bit_mask;
            return true;
        }
        if self.sparse_slots.is_empty() {
            self.sparse_slots = vec![usize::MAX; VISITED_SCOPE_SPARSE_INITIAL_SLOTS];
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::scope_hash(scope) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == scope {
                return false;
            }
            if existing == usize::MAX {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        if self.sparse_len.saturating_add(1).saturating_mul(4)
            > self.sparse_slots.len().saturating_mul(3)
        {
            self.grow_sparse_slots(self.sparse_slots.len().saturating_mul(2));
            let mask = self.sparse_slots.len() - 1;
            slot_index = Self::scope_hash(scope) & mask;
            while self.sparse_slots[slot_index] != usize::MAX {
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.sparse_slots[slot_index] = scope;
        self.sparse_len += 1;
        true
    }
}

/// Inline-first visited scope set; keeps 0- or 1-scope nodes heap-free while
/// using O(1) packed bitset + open-addressed overflow for multi-scope nodes.
struct VisitedScopes {
    first: usize,
    extra: Option<Box<VisitedScopeOverflow>>,
}

impl Default for VisitedScopes {
    fn default() -> Self {
        Self {
            first: usize::MAX,
            extra: None,
        }
    }
}

impl VisitedScopes {
    fn is_empty(&self) -> bool {
        self.first == usize::MAX
    }

    fn insert(&mut self, scope: usize) -> bool {
        if self.first == usize::MAX {
            self.first = scope;
            return true;
        }
        if self.first == scope {
            return false;
        }
        self.extra
            .get_or_insert_with(|| Box::new(VisitedScopeOverflow::default()))
            .insert(scope)
    }
}

#[derive(Default)]
struct ExpressionIndex {
    state_scopes: ScopeList,
    state_visit: Option<usize>,
    visited_scopes: VisitedScopes,
    assigned: Option<typed::callable_values::RuntimeCallableContractHandle>,
}
#[derive(Default)]
struct TypeIndex {
    state_scopes: ScopeList,
    state_visit: Option<usize>,
    visited_scopes: VisitedScopes,
}
#[derive(Default)]
struct StatementIndex {
    scope: Option<usize>,
    assigned: Option<typed::callable_values::RuntimeCallableContractHandle>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ScopeCoordinate {
    kind: u8,
    owner: (u32, u32),
    supplying_owner: (u32, u32),
    parameters: (u32, u32, u32),
    result: (u32, u32),
    type_parameters: (u32, u32, u32),
    contract: (u32, u32),
}
impl CallOwner {
    fn coordinate(self) -> ScopeCoordinate {
        let handle = |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut coordinate = ScopeCoordinate {
            kind: 0,
            owner: handle(self.symbol()),
            supplying_owner: (0, 0),
            parameters: (0, 0, 0),
            result: (0, 0),
            type_parameters: (0, 0, 0),
            contract: (0, 0),
        };
        match self {
            Self::Declaration { .. } => {}
            Self::State { state, .. } => {
                coordinate.kind = 1;
                coordinate.supplying_owner = handle(state);
            }
            Self::Signature {
                lexical_owner,
                parameters,
                result,
                type_parameters,
                contract,
                ..
            } => {
                coordinate.kind = 2;
                coordinate.supplying_owner = handle(lexical_owner);
                coordinate.result = (result.arena_index(), result.generation());
                coordinate.parameters = (
                    parameters.start().arena_index(),
                    parameters.start().generation(),
                    parameters.count(),
                );
                coordinate.type_parameters = (
                    type_parameters.start().arena_index(),
                    type_parameters.start().generation(),
                    type_parameters.count(),
                );
                if let Some(contract) = contract {
                    coordinate.contract = (contract.arena_index(), contract.generation());
                }
            }
        }
        coordinate
    }
}
const SCOPE_BUCKET_INLINE_THRESHOLD: usize = 16;

#[derive(Default)]
struct ScopeBucket {
    entries: Vec<(ScopeCoordinate, usize)>,
    slots: Vec<Option<usize>>,
}

impl ScopeBucket {
    fn key_hash(coordinate: &ScopeCoordinate) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(coordinate) as usize
    }

    fn place_slot(slots: &mut [Option<usize>], coordinate: &ScopeCoordinate, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = Self::key_hash(coordinate) & mask;
        loop {
            if slots[slot_position].is_none() {
                slots[slot_position] = Some(entry_index);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (entry_index, (coordinate, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, coordinate, entry_index);
        }
        self.slots = slots;
    }

    fn lookup(&self, coordinate: ScopeCoordinate) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|(key, _)| *key == coordinate)
                .map(|(_, scope)| *scope);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = Self::key_hash(&coordinate) & mask;
        loop {
            let entry_index = self.slots[slot_position]?;
            let (key, scope) = self.entries[entry_index];
            if key == coordinate {
                return Some(scope);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, coordinate: ScopeCoordinate, scope: usize) {
        let entry_index = self.entries.len();
        self.entries.push((coordinate, scope));
        let entry_count = self.entries.len();
        if entry_count <= SCOPE_BUCKET_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = entry_count
                .saturating_mul(2)
                .max(SCOPE_BUCKET_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_slots(capacity);
            return;
        }
        if entry_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
            return;
        }
        Self::place_slot(&mut self.slots, &coordinate, entry_index);
    }
}

struct CallScopes {
    declarations: ArenaAssociations<symbols::Symbol, ScopeBucket>,
    owners: Vec<CallOwner>,
}
impl CallScopes {
    fn prepare(program: &typed::TypedTrees) -> Self {
        Self {
            declarations: ArenaAssociations::prepare(
                program
                    .symbols
                    .symbols()
                    .nodes()
                    .iter()
                    .map(|(handle, _)| handle),
            ),
            owners: vec![CallOwner::default()],
        }
    }
    fn intern(&mut self, owner: CallOwner) -> Result<usize, Diagnostic> {
        if owner == CallOwner::default() {
            return Ok(0);
        }
        let scopes = self.declarations.get_mut(owner.symbol()).ok_or_else(|| {
            Diagnostic::error("runtime callable scope has a stale declaration owner")
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
        let coordinate = owner.coordinate();
        if let Some(scope) = scopes.lookup(coordinate) {
            // Retained trait scope is obtained once from the exact supplying
            // declaration. Check its full value rather than treating the
            // coordinate as a semantic substitute for that application.
            if self.owners[scope] != owner {
                return Err(Diagnostic::error(
                    "internal compiler error: runtime callable scope changed its recorded application",
                )
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
            }
            return Ok(scope);
        }
        let scope = self.owners.len();
        self.owners.push(owner);
        scopes.insert(coordinate, scope);
        Ok(scope)
    }
    fn owner(&self, scope: usize) -> CallOwner {
        self.owners[scope]
    }
}

struct CallIndexes {
    expressions: ArenaAssociations<typed::expression::ExpressionNode, ExpressionIndex>,
    references: ArenaAssociations<typed::types::TypeReferenceNode, TypeIndex>,
    statements: ArenaAssociations<typed::statement::StatementNode, StatementIndex>,
    contracts: ArenaAssociations<typed::callable_values::RuntimeCallableContract, bool>,
    scopes: CallScopes,
}
impl CallIndexes {
    fn collect(
        program: &typed::TypedTrees,
        cohort: Option<&crate::lowerer::TypingCohort<'_>>,
    ) -> Result<Self, Diagnostic> {
        let mut contexts = Self {
            expressions: ArenaAssociations::prepare(
                program
                    .expression_table
                    .iter_backing_expressions()
                    .map(|(handle, _)| handle),
            ),
            references: ArenaAssociations::prepare(
                program
                    .type_reference_table
                    .type_reference_rows()
                    .map(|(handle, _)| handle),
            ),
            statements: ArenaAssociations::default(),
            contracts: ArenaAssociations::prepare(
                program
                    .runtime_callable_contracts
                    .iter()
                    .map(|(handle, _)| handle),
            ),
            scopes: CallScopes::prepare(program),
        };
        for (ordinal, machine) in program.machines().iter().enumerate() {
            if cohort.is_some_and(|cohort| !cohort.owns_machine(ordinal, machine.symbol)) {
                continue;
            }
            for state in program.machine_states(machine) {
                let owner = CallOwner::State {
                    machine: machine.symbol,
                    state: state.symbol,
                };
                let scope = contexts.scopes.intern(owner)?;
                let mut expressions = StateExpressions {
                    indexes: &mut contexts,
                    scope,
                    error: None,
                };
                for parameter in program.state_parameters(state) {
                    typed::references::visit_type_reference(
                        program,
                        &mut expressions,
                        parameter.type_reference,
                    );
                }
                typed::references::visit_type_reference(
                    program,
                    &mut expressions,
                    state.return_type,
                );
                for contract in program.state_contracts(state) {
                    for fact in contract.facts.handles() {
                        for &expression in program.tables.proof_fact_expression_roots(fact) {
                            typed::references::visit_expression(
                                program,
                                &mut expressions,
                                expression,
                            );
                        }
                    }
                }
                for (handle, statement) in program
                    .statement_table
                    .iter_statements(state.statement_nodes)
                {
                    if !program.statement_table.statement_is_valid(handle) {
                        return Err(Diagnostic::error(
                            "runtime callable inventory encountered a stale statement",
                        )
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
                    }
                    expressions.indexes.statements.retain(
                        handle,
                        StatementIndex {
                            scope: Some(scope),
                            assigned: None,
                        },
                    );
                    program
                        .tables
                        .visit_expression_roots(statement, |_, expression| {
                            typed::references::visit_expression(
                                program,
                                &mut expressions,
                                expression,
                            );
                        });
                }
                if let Some(error) = expressions.error {
                    return Err(error);
                }
            }
        }
        Ok(contexts)
    }
}

struct StateExpressions<'indexes> {
    indexes: &'indexes mut CallIndexes,
    scope: usize,
    error: Option<Diagnostic>,
}
impl Extend<symbols::SymbolHandle> for StateExpressions<'_> {
    fn extend<T: IntoIterator<Item = symbols::SymbolHandle>>(&mut self, _: T) {}
}
impl typed::references::TypedReferences for StateExpressions<'_> {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn collects_symbols(&self) -> bool {
        false
    }
    fn type_reference(&mut self, reference: typed::types::TypeReferenceHandle) -> bool {
        let Some(row) = self.indexes.references.get_mut(reference) else {
            self.error.get_or_insert_with(|| {
                Diagnostic::error(
                    "runtime callable state inventory encountered a stale type reference",
                )
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        };
        if row.state_visit == Some(self.scope) {
            return false;
        }
        row.state_visit = Some(self.scope);
        row.state_scopes.push(self.scope);
        true
    }
    fn callable_contract(
        &mut self,
        _: typed::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        false
    }
    fn expression(&mut self, expression: typed::expression::ExpressionHandle) -> bool {
        let Some(row) = self.indexes.expressions.get_mut(expression) else {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("runtime callable state inventory encountered a stale expression")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        };
        if row.state_visit == Some(self.scope) {
            return false;
        }
        row.state_visit = Some(self.scope);
        row.state_scopes.push(self.scope);
        true
    }
}

/// Type occurrences remain owned by their exact lexical/formal context while
/// binding runs before the other cohort normalization. Admission reads the final
/// normalized rows rather than a provisional or display-based identity.
#[derive(Default)]
pub(crate) struct RuntimeCallableAdmission {
    types: Vec<(Vec<CallOwner>, typed::types::TypeReferenceHandle)>,
}
impl RuntimeCallableAdmission {
    pub(crate) fn extend(&mut self, other: Self) {
        self.types.extend(other.types);
    }
}

struct CallInventory<'program> {
    program: &'program typed::TypedTrees,
    indexes: CallIndexes,
    cohort_declarations: Option<typed::references::DeclarationSelection>,
    owner: CallOwner,
    scope: usize,
    outer: Vec<(CallOwner, usize)>,
    pending_signature: Option<CallOwner>,
    active_contracts: Vec<typed::callable_values::RuntimeCallableContractHandle>,
    ordered: Vec<(CallOwner, CallUse)>,
    statements: Vec<(CallOwner, CallUse)>,
    statement: Option<typed::statement::StatementHandle>,
    admission: RuntimeCallableAdmission,
    type_frontier: usize,
    error: Option<Diagnostic>,
}
impl CallInventory<'_> {
    fn select_owner(&mut self, owner: CallOwner) {
        match self.indexes.scopes.intern(owner) {
            Ok(scope) => {
                self.owner = owner;
                self.scope = scope;
            }
            Err(error) => {
                self.error.get_or_insert(error);
            }
        }
    }
    fn push_ordered_expression(&mut self, expression: typed::expression::ExpressionHandle) {
        if matches!(self.owner, CallOwner::Signature { .. }) {
            self.ordered.push((
                self.indexes.scopes.owner(self.scope),
                CallUse::Expression(expression),
            ));
            return;
        }
        let owner_symbol = self.owner.symbol();
        let mut pushed = false;
        if let Some(row) = self.indexes.expressions.get(expression) {
            let (first, rest) = row.state_scopes.parts();
            if let Some(scope) = first {
                let scope_owner = self.indexes.scopes.owner(scope);
                if scope_owner.symbol() == owner_symbol {
                    self.ordered
                        .push((scope_owner, CallUse::Expression(expression)));
                    pushed = true;
                }
            }
            for &scope in rest {
                let scope_owner = self.indexes.scopes.owner(scope);
                if scope_owner.symbol() == owner_symbol {
                    self.ordered
                        .push((scope_owner, CallUse::Expression(expression)));
                    pushed = true;
                }
            }
        }
        if !pushed {
            self.ordered.push((
                self.indexes.scopes.owner(self.scope),
                CallUse::Expression(expression),
            ));
        }
    }
}
impl Extend<symbols::SymbolHandle> for CallInventory<'_> {
    fn extend<T: IntoIterator<Item = symbols::SymbolHandle>>(&mut self, _: T) {}
}
impl typed::references::TypedReferences for CallInventory<'_> {
    fn collects_symbols(&self) -> bool {
        false
    }
    fn declaration(&mut self, owner: symbols::SymbolHandle) -> bool {
        if let Some(cohort) = &self.cohort_declarations
            && !cohort.contains(owner)
        {
            return false;
        }
        self.select_owner(CallOwner::Declaration { owner });
        true
    }
    fn callable_signature(&mut self, signature: &typed::signature::StateSignature) {
        let runtime = self.active_contracts.last().copied().filter(|contract| {
            std::ptr::eq(
                &self
                    .program
                    .runtime_callable_contracts
                    .get(*contract)
                    .signature,
                signature,
            )
        });
        let lexical_owner = runtime.map_or(self.owner.symbol(), |contract| {
            self.program
                .runtime_callable_contracts
                .get(contract)
                .lexical_owner
        });
        let scope_owner = runtime.map_or(signature.symbol, |_| lexical_owner);
        self.pending_signature = Some(CallOwner::Signature {
            owner: signature.symbol,
            lexical_owner,
            parameters: signature.parameters,
            result: signature.return_type,
            type_parameters: signature.type_parameters,
            trait_scope: self
                .program
                .closed_requirement_application(scope_owner)
                .map(|application| application.trait_scope),
            contract: runtime,
        });
    }
    fn enter_lexical_scope(&mut self, owner: symbols::SymbolHandle) {
        self.outer.push((self.owner, self.scope));
        let owner = self
            .pending_signature
            .take()
            .filter(|signature| signature.symbol() == owner)
            .unwrap_or(CallOwner::Declaration { owner });
        self.select_owner(owner);
    }
    fn leave_lexical_scope(&mut self) {
        if let Some((owner, scope)) = self.outer.pop() {
            self.owner = owner;
            self.scope = scope;
        }
    }
    fn callable_contract(
        &mut self,
        contract: typed::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        if !self.program.runtime_callable_contracts.is_valid(contract) {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("callable type lost its exact retained contract row")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        }
        let Some(entered) = self.indexes.contracts.get_mut(contract) else {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("callable type lost its exact retained contract index")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        };
        if std::mem::replace(entered, true) {
            return false;
        }
        let program = self.program;
        self.active_contracts.push(contract);
        typed::references::visit_signature(
            program,
            self,
            &program.runtime_callable_contracts.get(contract).signature,
        );
        self.active_contracts.pop();
        false
    }
    fn type_reference(&mut self, reference: typed::types::TypeReferenceHandle) -> bool {
        if !self
            .program
            .type_reference_table
            .contains_type_reference(reference)
        {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("runtime callable inventory encountered a stale type reference")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        }
        let Some(row) = self.indexes.references.get_mut(reference) else {
            self.error.get_or_insert_with(|| {
                Diagnostic::error(
                    "runtime callable inventory encountered an unindexed type reference",
                )
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        };
        if !row.visited_scopes.insert(self.scope) {
            return false;
        }
        if reference.arena_index() as usize > self.type_frontier
            && matches!(
                self.program.type_reference_table.type_reference(reference),
                typed::types::TypeReferenceNode::Callable { .. }
            )
        {
            let mut scopes = Vec::with_capacity(self.outer.len() + 1);
            scopes.extend(self.outer.iter().map(|(owner, _)| *owner));
            scopes.push(self.owner);
            if !matches!(self.owner, CallOwner::Signature { .. }) {
                scopes.extend(
                    row.state_scopes
                        .iter()
                        .map(|scope| self.indexes.scopes.owner(scope))
                        .filter(|owner| owner.symbol() == self.owner.symbol()),
                );
            }
            self.admission.types.push((scopes, reference));
        }
        true
    }
    fn expression(&mut self, expression: typed::expression::ExpressionHandle) -> bool {
        if !self
            .program
            .expression_table
            .expression_is_valid(expression)
        {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("runtime callable inventory encountered a stale expression")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        }
        let Some(row) = self.indexes.expressions.get_mut(expression) else {
            self.error.get_or_insert_with(|| {
                Diagnostic::error("runtime callable inventory encountered an unindexed expression")
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            });
            return false;
        };
        if matches!(self.owner, CallOwner::Signature { .. }) {
            return row.visited_scopes.insert(self.scope);
        }
        let owner_symbol = self.owner.symbol();
        let (first, rest) = row.state_scopes.parts();
        let mut any_matching_state = false;
        let mut entered = false;
        if let Some(scope) = first
            && self.indexes.scopes.owner(scope).symbol() == owner_symbol
        {
            any_matching_state = true;
            entered |= row.visited_scopes.insert(scope);
        }
        for &scope in rest {
            if self.indexes.scopes.owner(scope).symbol() == owner_symbol {
                any_matching_state = true;
                entered |= row.visited_scopes.insert(scope);
            }
        }
        if !any_matching_state {
            entered = row.visited_scopes.insert(self.scope);
        }
        entered
    }
    fn leave_expression(&mut self, expression: typed::expression::ExpressionHandle) {
        if self
            .program
            .expression_table
            .call_node(expression)
            .is_some_and(|call| call.runtime_call.is_some())
        {
            self.push_ordered_expression(expression);
        }
    }
    fn statement_handle(&mut self, statement: typed::statement::StatementHandle) {
        self.statement = Some(statement);
    }
    fn statement(&mut self, statement: &typed::statement::StatementNode) -> bool {
        if statement
            .as_call()
            .is_some_and(|call| call.runtime_call.is_some())
        {
            let Some(handle) = self.statement else {
                self.error.get_or_insert_with(|| {
                    Diagnostic::error("runtime statement call lost its retained statement owner")
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
                });
                return true;
            };
            let Some(scope) = self
                .indexes
                .statements
                .get(handle)
                .and_then(|row| row.scope)
            else {
                self.error.get_or_insert_with(|| {
                    Diagnostic::error("runtime statement call has no enclosing state")
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
                });
                return true;
            };
            self.statements
                .push((self.indexes.scopes.owner(scope), CallUse::Statement(handle)));
        }
        true
    }
}

/// The shared declaration walk supplies all current expression owners. Bind only
/// new or unresolved uses, in operand dependency order, before effect admission.
///
/// `retained_unchanged` says that no program-wide pass has rewritten a
/// retained declaration since the cohort began. Only then may a continuing
/// cohort walk just its own declarations.
pub(crate) fn bind_calls_in_cohort(
    program: &mut typed::TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    expression_frontier: usize,
    type_frontier: usize,
    retained_unchanged: bool,
    mut owners: Option<&mut crate::expressions::operand_owners::CohortOperandOwners>,
) -> Result<RuntimeCallableAdmission, Diagnostic> {
    let has_new_work = program
        .type_reference_table
        .type_reference_rows_from(type_frontier)
        .any(|(_, node)| matches!(node, typed::types::TypeReferenceNode::Callable { .. }))
        || program
            .expression_table
            .iter_expressions_from(expression_frontier + 1)
            .any(|(_, node)| {
                matches!(
                    node,
                    typed::expression::ExpressionNode::Call(call) if call.runtime_call.is_some()
                )
            })
        || (expression_frontier == cohort.typed_expressions
            && type_frontier == cohort.typed_type_references
            && program
                .machines()
                .iter()
                .enumerate()
                .filter(|(ordinal, machine)| cohort.owns_machine(*ordinal, machine.symbol))
                .any(|(_, machine)| {
                    program.machine_states(machine).iter().any(|state| {
                        program
                            .statement_table
                            .statements(state.statement_nodes)
                            .iter()
                            .any(|statement| {
                                statement
                                    .as_call()
                                    .is_some_and(|call| call.runtime_call.is_some())
                            })
                    })
                }));
    if !has_new_work {
        return Ok(RuntimeCallableAdmission::default());
    }
    // A continuing cohort walks only its own declarations. Retained
    // declarations were bound when their cohort closed, so the scoped walk
    // misses nothing unless a call site or callable type created since
    // `expression_frontier` / `type_frontier` lives outside the cohort. When
    // the walk did not reach every such site, the whole program is walked.
    // A program-wide pass may also have pointed a retained declaration at a
    // row the cohort reaches too; that row needs binding under both owners.
    let scoped = retained_unchanged && !cohort.is_fresh();
    let mut inventory = inventory_calls(program, scoped.then_some(cohort), type_frontier)?;
    if scoped && !inventory.reached_new_sites(expression_frontier, type_frontier) {
        inventory = inventory_calls(program, None, type_frontier)?;
    }
    let admission = inventory.admission;
    let mut indexes = inventory.indexes;
    for (owner, site) in inventory.ordered.into_iter().chain(inventory.statements) {
        let binding = match site {
            CallUse::Expression(expression) => program
                .expression_table
                .call_node(expression)
                .and_then(|call| call.runtime_call),
            CallUse::Statement(statement) => program
                .statement_table
                .statement(statement)
                .as_call()
                .and_then(|call| call.runtime_call),
        }
        .ok_or_else(|| {
            Diagnostic::error("runtime call lost its evaluated callee operand")
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
        let new_use = match site {
            CallUse::Expression(expression) => {
                expression.arena_index() as usize > expression_frontier
            }
            CallUse::Statement(_) => binding.callee.arena_index() as usize > expression_frontier,
        };
        if !new_use
            && program
                .runtime_callable_contracts
                .is_valid(binding.contract)
        {
            continue;
        }
        let type_reference = owner.result_type(program, binding.callee)?.ok_or_else(|| {
            Diagnostic::error(
                "runtime call callee has no complete declared value type in its exact lexical scope",
            )
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
            .with_source_span(program.expression_table.source_span(binding.callee))
        })?;
        let carrier = peel_runtime_callee_contract(program, type_reference)?;
        let contract = carrier.contract;
        if !contract.is_valid() {
            return Err(
                Diagnostic::error("the evaluated call operand is not a runtime callable")
                    .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
                    .with_source_span(program.expression_table.source_span(binding.callee)),
            );
        }
        if named_value_needs_destination(program, binding.callee) {
            prepare_named_value_for_contract(
                program,
                binding.callee,
                carrier.type_reference,
                owner.symbol(),
                contract,
            )?;
        }
        let assigned = match site {
            CallUse::Expression(expression) => indexes
                .expressions
                .get_mut(expression)
                .map(|row| &mut row.assigned),
            CallUse::Statement(statement) => indexes
                .statements
                .get_mut(statement)
                .map(|row| &mut row.assigned),
        }
        .ok_or_else(|| {
            Diagnostic::error("runtime call lost its exact retained invocation index")
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
        if assigned
            .replace(contract)
            .is_some_and(|previous| previous != contract)
        {
            return Err(Diagnostic::error(
                "one runtime call expression is shared by incompatible lexical contract scopes",
            )
            .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid));
        }
        match site {
            CallUse::Expression(expression) => {
                let typed::expression::ExpressionNode::Call(call) =
                    program.expression_table.expression_mut(expression)
                else {
                    return Err(
                        Diagnostic::error("runtime expression call changed while binding")
                            .with_refusal_kind(TypingRefusalKind::TypingStateDefect),
                    );
                };
                let Some(binding) = &mut call.runtime_call else {
                    return Err(Diagnostic::error(
                        "runtime expression call lost its callee while binding",
                    )
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
                };
                binding.contract = contract;
                if let Some(owners) = owners.as_deref_mut() {
                    owners.propagate_expression(program, expression);
                }
            }
            CallUse::Statement(statement) => {
                let Some(call) = program.statement_table.call_mut(statement) else {
                    return Err(
                        Diagnostic::error("runtime statement call changed while binding")
                            .with_refusal_kind(TypingRefusalKind::TypingStateDefect),
                    );
                };
                let Some(binding) = &mut call.runtime_call else {
                    return Err(Diagnostic::error(
                        "runtime statement call lost its callee while binding",
                    )
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
                };
                binding.contract = contract;
                if let Some(owners) = owners.as_deref_mut() {
                    owners.propagate_statement_under(
                        program,
                        owner.symbol(),
                        program.statement_table.statement(statement),
                    );
                }
            }
        }
    }
    Ok(admission)
}

/// Inventory the runtime calls and callable types under every declaration, or
/// only under `cohort`'s declarations when one is given. The walk only reads
/// the program; binding happens afterwards.
fn inventory_calls<'program>(
    program: &'program typed::TypedTrees,
    cohort: Option<&crate::lowerer::TypingCohort<'_>>,
    type_frontier: usize,
) -> Result<CallInventory<'program>, Diagnostic> {
    let mut inventory = CallInventory {
        program,
        indexes: CallIndexes::collect(program, cohort)?,
        cohort_declarations: cohort.map(|cohort| cohort.declarations(program)),
        owner: CallOwner::default(),
        scope: 0,
        outer: Vec::new(),
        pending_signature: None,
        active_contracts: Vec::new(),
        ordered: Vec::new(),
        statements: Vec::new(),
        statement: None,
        admission: RuntimeCallableAdmission::default(),
        type_frontier,
        error: None,
    };
    typed::references::visit_program(program, &mut inventory);
    // Retained arena storage is not another declaration root. The shared
    // walk follows each live Callable type into its complete signature.
    match inventory.error.take() {
        Some(error) => Err(error),
        None => Ok(inventory),
    }
}

/// Whether walking only `cohort`'s declarations reaches every runtime call and
/// callable type created since the cohort began, so binding the cohort needs
/// no whole-program walk.
#[cfg(test)]
pub(crate) fn cohort_walk_reaches_new_sites(
    program: &typed::TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
) -> Result<bool, Diagnostic> {
    let inventory = inventory_calls(program, Some(cohort), cohort.typed_type_references)?;
    Ok(inventory.reached_new_sites(cohort.typed_expressions, cohort.typed_type_references))
}

impl CallInventory<'_> {
    /// Whether the walk reached every runtime call expression created after
    /// `expression_frontier` and every callable type created after
    /// `type_frontier`. Only those rows can need binding or admission outside
    /// the walked declarations; reading them costs the size of the cohort.
    fn reached_new_sites(&self, expression_frontier: usize, type_frontier: usize) -> bool {
        let program = self.program;
        let reached_calls = program
            .expression_table
            .iter_expressions_from(expression_frontier + 1)
            .filter(|(_, node)| {
                matches!(
                    node,
                    typed::expression::ExpressionNode::Call(call) if call.runtime_call.is_some()
                )
            })
            .all(|(expression, _)| {
                self.indexes
                    .expressions
                    .get(expression)
                    .is_some_and(|row| !row.visited_scopes.is_empty())
            });
        reached_calls
            && program
                .type_reference_table
                .type_reference_rows_from(type_frontier)
                .filter(|(reference, node)| {
                    reference.arena_index() as usize > type_frontier
                        && matches!(node, typed::types::TypeReferenceNode::Callable { .. })
                })
                .all(|(reference, _)| {
                    self.indexes
                        .references
                        .get(reference)
                        .is_some_and(|row| !row.visited_scopes.is_empty())
                })
    }
}

pub(crate) fn admit_types(
    program: &typed::TypedTrees,
    admission: &RuntimeCallableAdmission,
) -> Result<(), Diagnostic> {
    if admission.types.is_empty() {
        return Ok(());
    }
    let mut seen = Vec::new();
    let mut binders = Vec::new();
    for (scopes, reference) in &admission.types {
        let typed::types::TypeReferenceNode::Callable { contract } =
            program.type_reference_table.type_reference(*reference)
        else {
            return Err(Diagnostic::error(
                "callable type changed its structural carrier before admission",
            )
            .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
        };
        if !program.runtime_callable_contracts.is_valid(*contract) {
            return Err(Diagnostic::error(
                "callable type has no retained contract for identity admission",
            )
            .with_refusal_kind(TypingRefusalKind::TypingStateDefect));
        }
        let row = program.runtime_callable_contracts.get(*contract);
        let mut owner = row.lexical_owner;
        seen.clear();
        binders.clear();
        while owner.is_valid() {
            if seen.contains(&owner) {
                return Err(
                    Diagnostic::error("callable type has a cyclic lexical scope")
                        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid),
                );
            }
            seen.push(owner);
            let exact_signature = scopes.iter().rev().find_map(|scope| match scope {
                CallOwner::Signature {
                    owner: formal_owner,
                    parameters,
                    type_parameters,
                    ..
                } if *formal_owner == owner => Some((*parameters, *type_parameters)),
                _ => None,
            });
            let generic_parameters = exact_signature.map_or_else(
                || program.declaration_type_parameters(owner),
                |(_, parameters)| program.data_type_parameters.span_or_empty(parameters),
            );
            for (ordinal, parameter) in generic_parameters.iter().enumerate() {
                if !binders
                    .iter()
                    .any(|(symbol, _)| *symbol == parameter.symbol)
                {
                    binders.push((
                        parameter.symbol,
                        format!("$Outer{}G{ordinal}", seen.len() - 1),
                    ));
                }
            }
            let value_parameters = exact_signature
                .map(|(parameters, _)| program.state_parameters.span_or_empty(parameters))
                .or_else(|| {
                    (program.symbols.get(owner).kind == symbols::SymbolKind::State)
                        .then(|| {
                            program
                                .state_by_symbol(owner)
                                .map(|state| program.state_parameters(state))
                        })
                        .flatten()
                });
            if let Some(parameters) = value_parameters {
                for (ordinal, parameter) in parameters.iter().enumerate() {
                    if !binders
                        .iter()
                        .any(|(symbol, _)| *symbol == parameter.symbol)
                    {
                        binders.push((
                            parameter.symbol,
                            format!("$Outer{}V{ordinal}", seen.len() - 1),
                        ));
                    }
                }
            }
            owner = program.symbols.get(owner).parent;
        }
        program
            .runtime_callable_type_identity(typed::type_identity::TypeIdentityRequest {
                binders: &binders,
                ..typed::type_identity::TypeIdentityRequest::ordinary(*reference)
            })
            .map_err(|error| {
                let diagnostic = Diagnostic::error(format!(
                    "runtime callable has no complete structural type identity: {error}"
                ))
                .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid);
                match program.symbols.symbol_source_span(row.signature.symbol) {
                    Some(span) => diagnostic.with_source_span(span),
                    None => diagnostic,
                }
            })?;
    }
    Ok(())
}

/// Source checking retains pairs whose dependent callable operands have no
/// complete identity yet. Their exact typed views must settle that comparison
/// before the cohort can become checked input.
pub(crate) fn validate_pending_token_shapes(
    source: &resolved::SymbolResolvedTrees,
    program: &typed::TypedTrees,
) -> Result<(), Diagnostic> {
    fn view(
        program: &typed::TypedTrees,
        symbol: symbols::SymbolHandle,
    ) -> Result<&typed::operator::OperatorDefinition, Diagnostic> {
        let mut views = program
            .machine_token_bindings()
            .iter()
            .chain(program.all_operators())
            .filter(|view| view.symbol == symbol);
        let Some(view) = views.next() else {
            return Err(Diagnostic::error(
                "pending operator operand comparison lost its exact typed declaration",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict));
        };
        if views.next().is_some() {
            return Err(Diagnostic::error(
                "pending operator operand comparison has ambiguous typed declarations",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict));
        }
        Ok(view)
    }

    for pending in &source.pending_token_shape_comparisons {
        let earlier = view(program, pending.earlier)?;
        let later = view(program, pending.later)?;
        let Some(spelling) = later.spelling else {
            return Err(Diagnostic::error(
                "pending operator operand comparison lost its fixed token",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict));
        };
        if earlier.spelling != Some(spelling) {
            return Err(Diagnostic::error(
                "pending operator operand comparison changed its fixed token",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict));
        }
        let key = |declaration: &typed::operator::OperatorDefinition| {
            typed::operator::operator_operand_signature(program, declaration).map_err(|error| {
                Diagnostic::error(format!(
                    "operator `{}` has no resolved operand identity: {error}",
                    program.operator_path_string(declaration.name),
                ))
                .with_refusal_kind(TypingRefusalKind::OperatorApplicationInvalid)
            })
        };
        let earlier_key = key(earlier)?;
        let later_key = key(later)?;
        // These are the modes retained in the source token-shape key. Lifetime
        // spelling and callable predicates/effects do not separate overloads.
        let modes_equal = program
            .operator_parameters(earlier)
            .iter()
            .map(|parameter| (parameter.is_mutable, parameter.is_const))
            .eq(program
                .operator_parameters(later)
                .iter()
                .map(|parameter| (parameter.is_mutable, parameter.is_const)));
        if earlier_key == later_key && modes_equal {
            let diagnostic = Diagnostic::error(format!(
                "`{}` binds the fixed operator token `{}` already bound by `{}` for the \
                 same owner and operand shape ({later_key}); a second spelling needs a \
                 distinct operand shape or a separate owner",
                program.operator_path_string(later.name),
                spelling.symbol(),
                program.operator_path_string(earlier.name),
            ))
            .with_refusal_kind(TypingRefusalKind::DuplicateOperatorBinding);
            return Err(match program.symbols.symbol_source_span(later.symbol) {
                Some(span) => diagnostic.with_source_span(span),
                None => diagnostic,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod named_value_tests {
    use super::*;
    use typed::expression::{ExpressionNode, TableNamePath};
    use typed::types::{TypeReferenceHandle, TypeReferenceNode};

    fn constrained(base_type: TypeReferenceHandle) -> TypeReferenceNode {
        TypeReferenceNode::Constrained {
            base_type,
            constraints: Default::default(),
        }
    }

    #[test]
    fn runtime_carrier_follows_the_full_chain_but_stops_at_a_reference() {
        let mut program = typed::TypedTrees::default();
        let contract = program
            .runtime_callable_contracts
            .insert(Default::default());
        let callable = program
            .type_reference_table
            .insert(TypeReferenceNode::Callable { contract });
        let mut destination = callable;
        for _ in 0..256 {
            destination = program
                .type_reference_table
                .insert(constrained(destination));
        }
        let carrier = peel_runtime_callee_contract(&program, destination).unwrap();
        assert_eq!(carrier.type_reference, callable);
        assert_eq!(carrier.contract, contract);

        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: destination,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let carrier = peel_runtime_callee_contract(&program, reference).unwrap();
        assert_eq!(carrier.type_reference, reference);
        assert!(!carrier.contract.is_valid());
    }

    #[test]
    fn runtime_carrier_refuses_cycles_stale_types_and_missing_contracts_before_selection() {
        use typed::callable_values::RuntimeCallableContractHandle;
        let mut program = typed::TypedTrees::default();
        let value = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::default()));
        let types = &mut program.type_reference_table;
        let first = types.insert(constrained(TypeReferenceHandle::invalid()));
        let second = types.insert(constrained(first));
        types.replace_type_reference(first, constrained(second));
        let cycle = types.insert(constrained(first));
        let stale = types.insert(constrained(TypeReferenceHandle::from_arena_index(999)));
        let missing_contract = types.insert(TypeReferenceNode::Callable {
            contract: RuntimeCallableContractHandle::invalid(),
        });
        let stale_contract = types.insert(TypeReferenceNode::Callable {
            contract: RuntimeCallableContractHandle::from_arena_index(999),
        });
        let wrapped = types.insert(constrained(missing_contract));
        for (destination, refusal) in [
            (cycle, TypingRefusalKind::RuntimeCallableInvalid),
            (stale, TypingRefusalKind::RuntimeCallableInvalid),
            (wrapped, TypingRefusalKind::TypingStateDefect),
            (stale_contract, TypingRefusalKind::TypingStateDefect),
        ] {
            let error = prepare_named_value(
                &mut program,
                value,
                destination,
                symbols::SymbolHandle::invalid(),
            )
            .expect_err("a malformed destination cannot select a machine");
            assert_eq!(
                error.refusal_kind,
                Some(diagnostics::RefusalKind::Typing(refusal))
            );
        }
        assert!(matches!(
            program.expression_table.expression(value),
            ExpressionNode::Name(_)
        ));
        assert_eq!(
            program
                .expression_table
                .static_machine_applications()
                .count(),
            0
        );
    }

    #[test]
    fn a_direct_machine_field_value_publishes_only_its_real_declarations() {
        use symbols::SymbolHandle;
        use typed::references::TypedReferences;

        #[derive(Default)]
        struct References(Vec<SymbolHandle>);
        impl Extend<SymbolHandle> for References {
            fn extend<I: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: I) {
                self.0.extend(symbols);
            }
        }
        impl TypedReferences for References {}

        let text = r#"
            data StoreOperation = machine(key: u64, value: u64) -> u64 reaches none;
            data Registry { store: StoreOperation; }
            machine take_value(key: u64, value: u64) -> u64 { value }
            machine main() -> Registry { let registry: Registry = Registry { store: take_value }; registry }
        "#;
        let program =
            crate::qualified_operator_home_tests::packages(&[(1, "registry.omg", text)], &[])
                .unwrap();
        let value = program
            .expression_table
            .iter_expressions()
            .find_map(|(_, node)| {
                let ExpressionNode::MachineValue(value) = node else {
                    return None;
                };
                Some(value)
            })
            .expect("the field initializer constructs the selected machine value");
        let dependencies = |value: &typed::callable_values::MachineValue| {
            let mut references = References::default();
            references.machine_value_dependencies(&program, value);
            references.0
        };
        let direct = dependencies(value);
        assert!(direct.contains(&value.selected.symbol));
        assert!(
            direct
                .iter()
                .all(|symbol| program.symbols.symbols().nodes().is_valid(*symbol))
        );

        // A conformance without its requirement still reaches the validator with both coordinates
        // intact; a requirement-only value (standalone conformer or explicit requirement binding)
        // omits the absent conformance handle while still publishing a stale requirement.
        let absent = SymbolHandle::invalid();
        let stale = SymbolHandle::from_arena_index(999_999);
        let mut conformance_only = value.clone();
        [conformance_only.conformance, conformance_only.requirement] = [stale, absent];
        assert!(
            dependencies(&conformance_only)
                .windows(2)
                .any(|symbols| symbols == [stale, absent])
        );
        let mut requirement_only = value.clone();
        [requirement_only.conformance, requirement_only.requirement] = [absent, stale];
        let requirement_only_deps = dependencies(&requirement_only);
        assert!(requirement_only_deps.contains(&stale));
        assert!(!requirement_only_deps.contains(&absent));
    }

    #[test]
    fn named_values_keep_the_applied_requirement_and_refuse_stale_members() {
        const TEXT: &str = r#"
trait Shrink<T> {
    machine shrink(scale: @T, value: u64) -> u64;
}
data Scale { unit: u8; }
TrimOne satisfies Shrink<Scale> {
    machine shrink(scale: @Scale, value: u64) -> u64 { value }
}
data ScaleOperation = machine(scale: @Scale, value: u64) -> u64 reaches none;
machine entry(scale: @Scale) -> u64 {
    let one: ScaleOperation = TrimOne::shrink;
    one(scale, 7)
}
"#;
        let (definitions, client) = TEXT.split_once("data ScaleOperation").unwrap();
        let definitions = definitions
            .replace("trait Shrink", "public trait Shrink")
            .replace("data Scale", "public data Scale")
            .replace("TrimOne satisfies", "public TrimOne satisfies");
        let client = format!("use kit/values.omg as kit;\ndata ScaleOperation{client}")
            .replace("@Scale", "@|kit|::Scale")
            .replace("TrimOne::shrink", "|kit|::TrimOne::shrink");
        let local = [("entry.omg", TEXT)];
        let imported = [
            ("kit/values.omg", definitions.as_str()),
            ("entry.omg", client.as_str()),
        ];
        for files in [local.as_slice(), imported.as_slice()] {
            let mut sources = crate::source_inputs::SourceMap::default();
            let mut syntax = syntax_trees::SyntaxTrees::default();
            for &(path, text) in files {
                let source = sources
                    .add_with_metadata(
                        std::path::Path::new("runtime_callables").join(path),
                        text.into(),
                        "runtime_callables".into(),
                        None,
                        source_admission::SourceOrigin::User,
                    )
                    .source_id;
                let tokens = crate::frontend_fixture::Lexer::new(text)
                    .tokenize()
                    .unwrap();
                crate::frontend_fixture::parse(&mut syntax, source, &tokens).unwrap();
            }
            let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
                &syntax,
                &sources,
                std::path::Path::new("core"),
            );
            let resolved = crate::resolution::test_support::resolve_complete(
                crate::resolution::ResolutionRequest {
                    syntax,
                    sources: Some(std::sync::Arc::new(sources)),
                    top_level_bindings: bindings,
                    retained_base: None,
                },
            )
            .unwrap();
            let named_members = resolved
                .tables
                .bodies
                .expressions
                .iter_expressions()
                .filter_map(|(expression, node)| match node {
                    resolved::expression::ExpressionNode::Name(path)
                        if path.members.count() > 1 =>
                    {
                        let members = resolved
                            .tables
                            .bodies
                            .expressions
                            .name_path_member_symbols(path.member_symbols);
                        members
                            .len()
                            .checked_sub(2)
                            .and_then(|position| members.get(position))
                            .filter(|namespace| {
                                resolved.symbols.symbols().nodes().is_valid(**namespace)
                                    && resolved.symbols.get(**namespace).kind
                                        == symbols::SymbolKind::Conformance
                            })
                            .map(|namespace| (expression, path, *namespace))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert!(!named_members.is_empty());
            for (expression, path, namespace) in named_members {
                let implementation = resolved
                    .conformances
                    .iter()
                    .find(|implementation| implementation.symbol == namespace)
                    .unwrap();
                let [row] = implementation.rows.as_slice() else {
                    panic!("the authored map has one exact public member");
                };
                assert_eq!(path.symbol, row.requirement);
                assert_ne!(path.symbol, row.realization_state);
                let members = resolved
                    .tables
                    .bodies
                    .expressions
                    .name_path_member_symbols(path.member_symbols);
                let (file_alias, declarations) = members.split_at(members.len() - 2);
                assert_eq!(declarations, &[implementation.symbol, row.requirement]);
                assert!(file_alias.iter().all(|symbol| !symbol.is_valid()));
                let public_selections = resolved
                .tables
                .bodies
                .expressions
                .authored_selection_occurrences(expression)
                .filter_map(|occurrence| resolved.authored_declaration_selections().get(occurrence))
                .filter(|selection| {
                    matches!(
                        selection.target(),
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(selected)
                            if selected.selected_symbol() == row.requirement
                    )
                })
                .count();
                assert_eq!(
                    public_selections, 1,
                    "the member keeps its exact authored occurrence"
                );
            }
            let mut program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
            let constructed = program
                .expression_table
                .iter_expressions()
                .filter_map(|(_, expression)| match expression {
                    ExpressionNode::MachineValue(value) => Some(value.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let [constructed] = constructed.as_slice() else {
                panic!("the one named operand must construct its callable value");
            };
            let (_, row, signature) = program
                .named_conformance_member(constructed.conformance, constructed.requirement)
                .unwrap()
                .unwrap();
            assert_eq!(constructed.requirement, row.requirement);
            assert_eq!(constructed.selected.symbol, row.realization_state);
            let machine = program.machine_by_symbol(row.realization_machine).unwrap();
            let Some([entry]) = program.machine_states(machine).as_array() else {
                panic!("the selected implementation must retain its exact entry");
            };
            assert_eq!(entry.symbol, constructed.selected.symbol);
            let actual = program.state_parameters(entry);
            let required = program.state_signature_parameters(signature);
            assert_eq!(actual.len(), required.len());
            for (actual, required) in actual.iter().zip(required) {
                let actual = program.normalized_type_identity_text(actual.type_reference);
                let required = program.normalized_type_identity_text(required.type_reference);
                assert!(!actual.is_empty() && !required.is_empty());
                assert_eq!(
                    actual, required,
                    "the requirement must retain Shrink<Scale>'s applied carrier",
                );
            }
            let lexical_owner = machine.symbol;
            let stale = symbols::SymbolHandle::from_parts(
                row.requirement.arena_index(),
                row.requirement.generation().checked_add(1).unwrap(),
            );
            let binding = program
                .expression_table
                .static_machine_application(constructed.application)
                .binding_declaration;
            assert_eq!(binding, machine.symbol);
            assert!(
                !program
                    .runtime_machine_value_identity(constructed, &[])
                    .unwrap()
                    .is_empty()
            );
            program
                .expression_table
                .static_machine_application_mut(constructed.application)
                .binding_declaration = symbols::SymbolHandle::invalid();
            assert_eq!(
                program.runtime_machine_value_identity(constructed, &[]),
                Err(typed::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedSymbol),
                "a retained application cannot lose its actual binding declaration",
            );
            program
                .expression_table
                .static_machine_application_mut(constructed.application)
                .binding_declaration = binding;
            let mut members = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut members, "TrimOne".into());
            program
                .expression_table
                .push_name_path_member(&mut members, "shrink".into());
            let value = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    head_symbol: constructed.conformance,
                    symbol: stale,
                    ..Default::default()
                }));
            let error = prepare_named_value(
                &mut program,
                value,
                constructed.type_reference,
                lexical_owner,
            )
            .unwrap_err();
            assert_eq!(
                error.refusal_kind,
                Some(diagnostics::RefusalKind::Typing(
                    TypingRefusalKind::RuntimeCallableInvalid,
                )),
                "{error:?}"
            );
            assert!(matches!(
                program.expression_table.expression(value),
                ExpressionNode::Name(_)
            ));
        }
    }

    #[test]
    fn call_scope_bucket_handles_inline_and_open_spill() {
        let mut bucket = ScopeBucket::default();
        let make_coordinate = |ordinal: u32| ScopeCoordinate {
            kind: 2,
            owner: (1, 1),
            supplying_owner: (ordinal, 1),
            parameters: (ordinal, 1, 2),
            result: (ordinal + 100, 1),
            type_parameters: (0, 0, 0),
            contract: (ordinal + 200, 1),
        };
        for ordinal in (1u32..=16u32).rev() {
            let coordinate = make_coordinate(ordinal);
            assert_eq!(bucket.lookup(coordinate), None);
            bucket.insert(coordinate, ordinal as usize);
        }
        assert!(bucket.slots.is_empty());
        for ordinal in 1u32..=16u32 {
            assert_eq!(
                bucket.lookup(make_coordinate(ordinal)),
                Some(ordinal as usize)
            );
        }

        // Spill past the inline-16 threshold in descending coordinate order.
        for ordinal in (17u32..=36u32).rev() {
            let coordinate = make_coordinate(ordinal);
            assert_eq!(bucket.lookup(coordinate), None);
            bucket.insert(coordinate, ordinal as usize);
        }
        assert!(!bucket.slots.is_empty());
        for ordinal in 1u32..=36u32 {
            assert_eq!(
                bucket.lookup(make_coordinate(ordinal)),
                Some(ordinal as usize)
            );
        }
        assert_eq!(bucket.lookup(make_coordinate(999)), None);
    }

    #[test]
    fn visited_scopes_handles_inline_dense_and_sparse_overflow() {
        let mut visited = VisitedScopes::default();
        assert!(visited.is_empty());

        // Single scope stays inline with zero heap allocation.
        assert!(visited.insert(17));
        assert!(!visited.is_empty());
        assert!(visited.extra.is_none());
        assert!(!visited.insert(17));
        assert!(visited.extra.is_none());

        // Additional dense scopes spill into packed u64 words across word boundaries.
        for scope in [0usize, 63, 64, 127, 128, 500, 65_535] {
            assert!(visited.insert(scope));
            assert!(!visited.insert(scope));
        }
        assert!(!visited.insert(17));

        // Scopes beyond dense range spill into open-addressed sparse table and grow cleanly.
        let sparse_base = VISITED_SCOPE_MAX_DENSE_WORDS * 64;
        for offset in (0usize..40).rev() {
            let scope = sparse_base + offset * 7;
            assert!(visited.insert(scope));
            assert!(!visited.insert(scope));
        }
        for offset in 0usize..40 {
            let scope = sparse_base + offset * 7;
            assert!(!visited.insert(scope));
        }
    }
}
