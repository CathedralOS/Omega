//! A product keeps the source identities that minted its nominal storage.
//! Retain an actual application from the same typed owner while reading; the
//! product factory must not reconstruct one from a name after checking.

mod application_regions;
mod applications;
mod correspondence;
mod layouts;
mod opaque;
#[cfg(test)]
mod tests;

pub(in crate::read) use application_regions::{
    RetainedRegion, bind_elided_member_regions, retained_regions,
};
pub(in crate::read) use applications::{
    is_erased_value_index, same_application, source_application, source_application_in_scope,
};

#[cfg(test)]
use crate::body::RecordType;
use crate::read::Program;
#[cfg(test)]
use crate::read::places::RecordSource;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::MachineId;
#[cfg(test)]
use semantic_vocabulary::StructuralTypeId;
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

/// References share one canonical carrier storage identity across domain
/// qualifications; their referent domains live on the referent path.
pub(in crate::read) fn reference_storage_identity(
    typed: &crate::source_state::TypedTrees,
    scope: &crate::source_state::SourceTypeScope,
    reference: TypeReferenceHandle,
) -> Option<String> {
    let identity = scope.declared_carrier_identity(typed, reference)?;
    typed.type_identity_text(identity)
}

/// A selected layout changes storage, while the record's fields and ownership
/// still come from its semantic argument. Keep the original storage occurrence
/// separately so different policies cannot reuse one record identity.
pub(super) fn semantic_reference_with_plan<'a>(
    typed: &crate::source_state::TypedTrees,
    reference: TypeReferenceHandle,
    machine: MachineId,
    find_plan: impl FnOnce() -> Option<&'a crate::source_state::PlanLaidLayout>,
) -> Checked<TypeReferenceHandle> {
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return Err(malformed(machine, "record source reference is unavailable"));
    }
    let storage = typed.layout_storage_arguments(reference);
    let plan = find_plan();
    match (storage, plan) {
        (None, None) => Ok(reference),
        (Some(storage), Some(plan))
            if typed.normalized_type_identity(storage.semantic_type)
                == typed.normalized_type_identity(plan.semantic_type)
                && typed.normalized_type_identity(storage.application)
                    == typed.normalized_type_identity(plan.application) =>
        {
            Ok(plan.semantic_type)
        }
        // The authored application already fixes the logical fields. Its
        // target geometry is required only when a consumer asks for it.
        (Some(storage), None) => Ok(storage.semantic_type),
        _ => Err(malformed(
            machine,
            "layout plan does not describe this storage application",
        )),
    }
}

/// Why a static machine argument selects no machine of its parameter.
pub(super) enum SelectedMachine {
    Unserved(&'static str),
    Rejected(&'static str),
}

/// The machine a static machine argument of a record application selects,
/// when it has exactly the formals and result `required` declares once the
/// application's arguments stand for the declaration's binders in their supplying scopes.
pub(super) fn selected_sampler(
    typed: &crate::source_state::TypedTrees,
    required: &crate::source_state::signature::StateSignature,
    supplied: &crate::source_state::SourceTypeApplication,
    signature_scope: &crate::source_state::SourceTypeScope,
) -> Result<SymbolHandle, SelectedMachine> {
    use SelectedMachine::{Rejected, Unserved};
    let argument = supplied.reference;
    let selected = typed
        .static_operand_from_type_reference(argument)
        .map_err(|_| Unserved("record machine argument that names no machine"))?;
    let symbol = selected.symbol;
    if !typed.symbols.symbols().nodes().is_valid(symbol)
        || selected.application.is_some()
        || selected.evidence_projection.is_some()
        || selected.const_literal.is_some()
    {
        return Err(Unserved(
            "record machine argument that names no closed machine",
        ));
    }
    let owner = match typed.symbols.get(symbol).kind {
        symbols::SymbolKind::Machine => symbol,
        symbols::SymbolKind::State => typed.symbols.get(symbol).parent,
        symbols::SymbolKind::MachineParameter | symbols::SymbolKind::TypeParameter => {
            if !supplied.scope.admits_argument(typed, argument) {
                return Err(Unserved(
                    "record machine argument still names an unbound parameter",
                ));
            }
            let parent = typed.symbols.get(symbol).parent;
            let contract = typed
                .declaration_type_parameters(parent)
                .iter()
                .find(|parameter| parameter.symbol == symbol)
                .and_then(|parameter| match &parameter.kind {
                    crate::source_state::data::TypeParameterKind::Machine { contract } => {
                        typed.machine_parameter_contract_view(contract)
                    }
                    _ => None,
                })
                .ok_or(Unserved(
                    "record machine argument still names an unbound parameter",
                ))?;
            let actual = match contract {
                crate::source_state::data::MachineParameterContractView::Structural(signature) => {
                    signature
                }
                crate::source_state::data::MachineParameterContractView::Nominal {
                    requirement,
                    ..
                } => requirement,
            };
            let same = |selected: TypeReferenceHandle, declared: TypeReferenceHandle| {
                let expected = signature_scope.type_identity(typed, declared);
                selected.is_valid()
                    && declared.is_valid()
                    && supplied.scope.type_identity(typed, selected) == expected
            };
            let formals = typed
                .state_parameters
                .span(actual.parameters)
                .unwrap_or_default();
            let declared = typed
                .state_parameters
                .span(required.parameters)
                .unwrap_or_default();
            if formals.len() != declared.len()
                || formals
                    .iter()
                    .zip(declared.iter())
                    .any(|(formal, declared)| !same(formal.type_reference, declared.type_reference))
                || !same(actual.return_type, required.return_type)
            {
                return Err(Rejected(
                    "a static machine argument must have its parameter's formals and result",
                ));
            }
            return Ok(symbol);
        }
        _ => return Err(Unserved("record machine argument that names no machine")),
    };
    let machine = typed
        .machine_by_symbol(owner)
        .ok_or(Unserved("record machine argument that names no machine"))?;
    if !typed.machine_type_parameters(machine).is_empty() {
        return Err(Unserved("record machine argument that is generic"));
    }
    let entry = typed
        .machine_states(machine)
        .first()
        .ok_or(Unserved("record machine argument without its entry"))?;
    if symbol != owner && symbol != entry.symbol {
        return Err(Unserved(
            "record machine argument selects a state other than the machine entry",
        ));
    }
    let same = |selected: TypeReferenceHandle, declared: TypeReferenceHandle| {
        let expected = signature_scope.type_identity(typed, declared);
        selected.is_valid()
            && declared.is_valid()
            && typed.normalized_type_identity(selected) == expected
    };
    let formals = typed
        .state_parameters
        .span(entry.parameters)
        .unwrap_or_default();
    let declared = typed
        .state_parameters
        .span(required.parameters)
        .unwrap_or_default();
    if formals.len() != declared.len()
        || formals
            .iter()
            .zip(declared.iter())
            .any(|(formal, declared)| !same(formal.type_reference, declared.type_reference))
        || !same(entry.return_type, required.return_type)
    {
        // generics.md: "The selected argument must satisfy the full
        // callable contract."
        return Err(Rejected(
            "a static machine argument must have its parameter's formals and result",
        ));
    }
    // A record selection is itself a use of the machine contract, even if
    // this program only projects the state and never calls the sampler.
    // As for a concrete machine passed to a mathematical template, a
    // conditional definition needs evidence at the required input domain.
    let clauses = typed.machine_contracts(machine);
    let entry_clauses = typed.state_contracts(entry);
    if clauses.len() != machine.contracts.len() || entry_clauses.len() != entry.contracts.len() {
        return Err(Unserved("record machine argument lost its contracts"));
    }
    if clauses.iter().chain(entry_clauses).any(|clause| {
        clause.kind == crate::source_state::signature::SignatureContractKind::Requires
            && (!clause.facts.is_empty() || clause.binding.is_some())
    }) {
        return Err(Unserved("record machine argument with an unproved premise"));
    }
    Ok(machine.symbol)
}

/// A supplied operation record must implement the exact trait application at this use.
pub(super) fn check_record_operations(
    typed: &crate::source_state::TypedTrees,
    mut required: crate::source_state::trait_definition::AppliedTraitScope<'_>,
    receiving_scope: &crate::source_state::SourceTypeScope,
    argument: &crate::source_state::SourceTypeApplication,
) -> crate::source_state::static_operand_binding::Served<()> {
    use crate::source_state::static_operand_binding::{require_static_record_schema, unserved};
    let mut outer = Some(receiving_scope);
    while let Some(frame) = outer {
        if let Some((binder, _)) = frame.substitutions.first() {
            let owner = typed.symbols.get(*binder).parent;
            required = required
                .under_invocation(typed, owner, owner, &frame.substitutions, &[])
                .ok_or_else(|| unserved("record operation parameter lost its applied schema"))?;
        }
        outer = frame.parent.as_deref();
    }
    match typed
        .type_reference_table
        .type_reference(argument.reference)
    {
        TypeReferenceNode::Named { symbol, .. } => {
            require_static_record_schema(typed, &required, *symbol)?;
            if typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter
                && !argument.scope.admits_argument(typed, argument.reference)
            {
                return Err(unserved(
                    "record operation argument has an unresolved supplying binder",
                ));
            }
            Ok(())
        }
        TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } => {
            let Some(selected) = typed.conformance_by_symbol(*base_symbol) else {
                return Err(unserved(
                    "record operation argument needs its exact named value",
                ));
            };
            let parameters = typed.conformance_type_parameters(selected);
            let supplied_args = typed
                .type_reference_table
                .type_reference_handles(*arguments);
            if lifetime_arguments.len() != selected.lifetime_parameters.len()
                || supplied_args.len() != parameters.len()
            {
                return Err(unserved(
                    "record operation argument has wrong number of static arguments",
                ));
            }
            let Some(mut actual) =
                crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                    typed, selected,
                )
            else {
                return Err(unserved(
                    "record operation argument lost its complete schema application",
                ));
            };
            if !parameters.is_empty() || !selected.lifetime_parameters.is_empty() {
                let substitutions = parameters
                    .iter()
                    .zip(supplied_args.iter())
                    .map(|(parameter, arg)| (parameter.symbol, *arg))
                    .collect::<Vec<_>>();
                let lifetime_bindings = selected
                    .lifetime_parameters
                    .iter()
                    .zip(lifetime_arguments.iter())
                    .map(|(parameter, arg)| {
                        crate::source_state::static_applications::StaticMachineLifetimeBinding {
                            parameter: parameter.clone(),
                            argument: arg.clone(),
                        }
                    })
                    .collect::<Vec<_>>();
                actual = actual
                    .under_invocation(
                        typed,
                        selected.symbol,
                        selected.symbol,
                        &substitutions,
                        &lifetime_bindings,
                    )
                    .ok_or_else(|| unserved("record operation argument lost its applied schema"))?;
            }
            if !required.same_application(typed, &actual) {
                return Err(crate::source_state::static_operand_binding::Stop::Rejected(
                    "a static record operand has another declared schema".into(),
                ));
            }
            Ok(())
        }
        _ => Err(unserved(
            "record operation argument needs its exact named value",
        )),
    }
}

fn malformed(machine: MachineId, detail: &'static str) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}
