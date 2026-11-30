//! A product keeps the source identities that minted its nominal storage.
//! Retain an actual application from the same typed owner while reading; the
//! product factory must not reconstruct one from a name after checking.
use crate::read::refuse_at;

use crate::source_state::data::DataDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{
    SourceFieldCorrespondence, SourceRecordCorrespondence, SourceTypeApplication,
};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

mod layouts;
mod opaque;

use crate::Unserved;
use crate::body::RecordType;
use crate::read::{Program, places::RecordSource};

/// Scalar domains are part of the referenced primitive storage. A record
/// reference instead records its domains on the path to the referent.
pub(in crate::read) fn reference_storage_identity(
    typed: &crate::source_state::TypedTrees,
    scope: &crate::source_state::SourceTypeScope,
    reference: TypeReferenceHandle,
    scalar_referent: bool,
) -> Option<String> {
    let identity = if scalar_referent {
        scope.type_identity(typed, reference)
    } else {
        scope.declared_carrier_identity(typed, reference)?
    };
    typed.type_identity_text(identity)
}

/// A selected layout changes storage, while the record's fields and ownership
/// still come from its semantic argument. Keep the original storage occurrence
/// separately so different policies cannot reuse one record identity.
fn semantic_reference_with_plan<'a>(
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
enum SelectedMachine {
    Unserved(&'static str),
    Rejected(&'static str),
}

/// The machine a static machine argument of a record application selects,
/// when it has exactly the formals and result `required` declares once the
/// application's arguments stand for the declaration's binders in their supplying scopes.
fn selected_sampler(
    typed: &crate::source_state::TypedTrees,
    required: &crate::source_state::signature::StateSignature,
    argument: TypeReferenceHandle,
    signature_scope: &crate::source_state::SourceTypeScope,
) -> Result<SymbolHandle, SelectedMachine> {
    use SelectedMachine::{Rejected, Unserved};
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
            return Err(Unserved(
                "record machine argument still names an unbound parameter",
            ));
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
fn check_record_operations(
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
    let TypeReferenceNode::Named { symbol, .. } = typed
        .type_reference_table
        .type_reference(argument.reference)
    else {
        return Err(unserved(
            "record operation argument needs its exact named value",
        ));
    };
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

/// A runtime-capable `Value` binder (`data Index<Limit: u32>`) whose value
/// does not enter any field type or array extent shares one physical record
/// storage (`Index<()>`), carrying the bound value in an erased scalar field.
/// `const` binders remain static specialization keys.
pub(in crate::read) fn is_erased_value_index(
    typed: &crate::source_state::TypedTrees,
    template: &DataDefinition,
    parameter: &crate::source_state::data::TypeParameter,
) -> bool {
    use crate::source_state::data::{DataMember, TypeParameterKind};
    use crate::source_state::types::PrimitiveType;
    let TypeParameterKind::Value { type_reference } = parameter.kind else {
        return false;
    };
    typed
        .data_members(template)
        .iter()
        .all(|member| matches!(member, DataMember::Field(_)))
        && typed.independent_value_index(template.symbol, parameter)
        && matches!(
            typed.primitive_type_reference(type_reference),
            Some(PrimitiveType::Integer(_) | PrimitiveType::Bool)
        )
}

fn is_runtime_value_argument(
    typed: &crate::source_state::TypedTrees,
    scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
    argument: TypeReferenceHandle,
) -> bool {
    let Ok(supplied) = scope.supplied_type_reference(typed, argument) else {
        return false;
    };
    match typed
        .type_reference_table
        .type_reference(supplied.reference)
    {
        TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => matches!(
            typed.symbols.get(*symbol).kind,
            symbols::SymbolKind::Parameter | symbols::SymbolKind::Local
        ),
        TypeReferenceNode::ConstExpression(_) => true,
        _ => false,
    }
}

pub(in crate::read) fn source_application(
    typed: &crate::source_state::TypedTrees,
    data: &DataDefinition,
    reference: TypeReferenceHandle,
    machine: MachineId,
) -> Checked<SourceTypeApplication> {
    source_application_in_scope(typed, data, reference, machine, Default::default())
}

pub(in crate::read) fn source_application_in_scope(
    typed: &crate::source_state::TypedTrees,
    data: &DataDefinition,
    reference: TypeReferenceHandle,
    machine: MachineId,
    scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
) -> Checked<SourceTypeApplication> {
    let semantic = semantic_reference_with_plan(typed, reference, machine, || {
        typed.plan_laid_layout_for_type(reference)
    })?;
    checked_source_application(
        typed, data, reference, semantic, machine, scope, false, false,
    )
}

/// The storage reader keeps the region of each substituted borrow.
/// Other callers use the region-free entrance above for nominal equations.
#[allow(clippy::too_many_arguments)]
fn checked_source_application(
    typed: &crate::source_state::TypedTrees,
    data: &DataDefinition,
    reference: TypeReferenceHandle,
    semantic: TypeReferenceHandle,
    machine: MachineId,
    scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
    borrowed_storage: bool,
    executable_storage: bool,
) -> Checked<SourceTypeApplication> {
    use crate::source_state::data::TypeParameterKind;
    let unavailable = |detail| refuse_at(machine, Unserved::Type(detail));
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
        || !data.symbol.is_valid()
    {
        return Err(malformed(
            machine,
            "record source application has no retained reference or declaration",
        ));
    }
    // Closure supplies a substituted declaration, not evidence that its
    // generic arguments satisfy additional requirements. Those premises must
    // remain expressible at this entrance; unsupported ones are refused.
    // A lifetime binder is not an unresolved binder of the record: lifetimes.md,
    // "Lifetime arguments are erased regions, separate from runtime generic
    // arity, layout and monomorphization", so every application of the
    // declaration, elided or named, is this one record. Whether the lifetimes
    // an occurrence names are declared is judged where its type is read
    // (`lifetime_application`); the storage correspondence has nothing to keep.
    if !data.type_parameters.is_empty() {
        return Err(unavailable(
            "record application with unresolved type binders",
        ));
    }
    let selected = typed
        .data_application_definition(semantic)
        .or_else(|| typed.closed_data_definition(semantic))
        .ok_or_else(|| unavailable("record application without its exact retained declaration"))?;
    if selected != data {
        return Err(malformed(
            machine,
            "record application selects another retained declaration",
        ));
    }
    let mut substitutions = Vec::new();
    if let Some(origin) = data.generic_instance {
        if !typed.type_reference_table.contains_type_reference(origin)
            || typed.normalized_type_identity(origin) != typed.normalized_type_identity(semantic)
        {
            return Err(malformed(
                machine,
                "record instance lost its complete originating application",
            ));
        }
        let TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } = typed.type_reference_table.type_reference(origin)
        else {
            return Err(malformed(
                machine,
                "record instance origin is not a generic application",
            ));
        };
        let template = typed
            .unique_data_definition_by_symbol(*base_symbol)
            .ok_or_else(|| malformed(machine, "record application has no unique template"))?;
        // Specializing the value/type arguments must not change the set of
        // lifetime binders. The use of this record carries their actual
        // regions, not the shared storage description.
        if template.lifetime_parameters != data.lifetime_parameters
            || (!lifetime_arguments.is_empty()
                && lifetime_arguments.len() != template.lifetime_parameters.len())
        {
            return Err(malformed(
                machine,
                "record application changed its lifetime binders",
            ));
        }
        if !template.conformance_bounds.is_empty() || !data.conformance_bounds.is_empty() {
            return Err(unavailable(
                "record application whose generic premises are not lowered",
            ));
        }
        if template.cleanup_selection.is_some()
            || data.cleanup_selection.is_some()
            || template.quotient.is_some()
            || data.quotient.is_some()
        {
            return Err(unavailable(
                "record application with unlowered cleanup or quotient premises",
            ));
        }
        if template.supply_mode != data.supply_mode
            || template.properties != data.properties
            || template.zero_gated != data.zero_gated
            || template.retired_identities != data.retired_identities
            || template.requires_facts != data.requires_facts
            || template.predicate_subject_symbol != data.predicate_subject_symbol
        {
            return Err(malformed(
                machine,
                "record application changed its declaration's storage obligations",
            ));
        }
        let parameters = typed.data_type_parameters(template);
        let arguments = typed
            .type_reference_table
            .type_reference_handles(*arguments);
        if parameters.len() != arguments.len() {
            return Err(malformed(
                machine,
                "record application lost its complete argument tuple",
            ));
        }
        let mut binders = Vec::with_capacity(parameters.len());
        let signature_scope = || crate::source_state::SourceTypeScope {
            parent: Some(scope.clone()),
            substitutions: parameters
                .iter()
                .zip(arguments)
                .map(|(parameter, argument)| (parameter.symbol, *argument))
                .collect(),
            rigid_parameters: Vec::new(),
        };
        for (parameter, argument) in parameters.iter().zip(arguments) {
            if !parameter.symbol.is_valid()
                || typed.symbols.get(parameter.symbol).parent != template.symbol
                || typed.symbols.get(parameter.symbol).kind
                    != match parameter.kind {
                        TypeParameterKind::Machine { .. } => symbols::SymbolKind::MachineParameter,
                        _ => symbols::SymbolKind::TypeParameter,
                    }
                || !typed
                    .type_reference_table
                    .contains_type_reference(*argument)
            {
                return Err(malformed(
                    machine,
                    "record application has a foreign binder or argument",
                ));
            }
            if parameter.bounds != crate::source_state::data::DataProperties::default() {
                use crate::source_state::static_operand_binding::{
                    Stop, type_argument_meets_bounds,
                };
                if parameter.kind != TypeParameterKind::Type {
                    return Err(unavailable("record property bound on a non-type parameter"));
                }
                let supplied = scope
                    .supplied_type_reference(typed, *argument)
                    .map_err(|reason| malformed(machine, reason))?;
                type_argument_meets_bounds(typed, parameter, supplied.reference).map_err(
                    |stop| match stop {
                        Stop::Rejected(reason) => {
                            let at = crate::SourceOrigin::of(
                                typed
                                    .symbols
                                    .symbol_source_span(parameter.symbol)
                                    .unwrap_or_default(),
                            );
                            crate::reject(machine, at, reason)
                        }
                        Stop::Unserved(reason) => crate::read::unavailable(machine, reason),
                        Stop::Defect(reason) => malformed(machine, reason),
                    },
                )?;
            }
            let mut runtime_value_argument = false;
            match &parameter.kind {
                TypeParameterKind::Type => {}
                // A static machine argument selects one declared machine with
                // exactly the parameter's formals and result at the
                // application's other arguments. Its symbol is the whole
                // argument: it names no regions and no further binder.
                TypeParameterKind::Machine {
                    contract:
                        crate::source_state::data::MachineParameterContract::Structural(required),
                } => {
                    if executable_storage
                        && (template.supply_mode != language_core::DataSupplyMode::BoundaryOpaque
                            || data.supply_mode != language_core::DataSupplyMode::BoundaryOpaque)
                    {
                        return Err(crate::reject(
                            machine,
                            crate::SourceOrigin::of(
                                typed
                                    .symbols
                                    .symbol_source_span(parameter.symbol)
                                    .unwrap_or_default(),
                            ),
                            "finite-layout data cannot take a static machine binder",
                        ));
                    }
                    let supplied = scope
                        .supplied_type_reference(typed, *argument)
                        .map_err(|why| malformed(machine, why))?;
                    selected_sampler(typed, required, supplied.reference, &signature_scope())
                        .map_err(|stop| match stop {
                            SelectedMachine::Unserved(what) => {
                                let mut refusal = unavailable(what);
                                refusal.detail.push_str(&format!(
                                    " `{}` for parameter `{}` of `{}`",
                                    typed.display_type_reference_with_constraints(
                                        supplied.reference
                                    ),
                                    parameter.name.as_str(),
                                    template.name.as_str(),
                                ));
                                refusal
                            }
                            SelectedMachine::Rejected(rule) => crate::reject(
                                machine,
                                crate::SourceOrigin::of(
                                    typed
                                        .symbols
                                        .symbol_source_span(parameter.symbol)
                                        .unwrap_or_default(),
                                ),
                                rule,
                            ),
                        })?;
                    binders.push(parameter.symbol);
                    substitutions.push((parameter.symbol, *argument));
                    continue;
                }
                &TypeParameterKind::Const { type_reference }
                | &TypeParameterKind::Value { type_reference } => {
                    if matches!(parameter.kind, TypeParameterKind::Const { .. })
                        && let Some(required) =
                            typed.static_record_schema(type_reference, template.symbol)
                    {
                        let supplied = scope
                            .supplied_type_reference(typed, *argument)
                            .map_err(|why| malformed(machine, why))?;
                        use crate::source_state::static_operand_binding::Stop;
                        check_record_operations(typed, required, &signature_scope(), &supplied)
                            .map_err(|stop| match stop {
                                Stop::Rejected(reason) => crate::reject(
                                    machine,
                                    crate::SourceOrigin::of(
                                        typed
                                            .symbols
                                            .symbol_source_span(parameter.symbol)
                                            .unwrap_or_default(),
                                    ),
                                    reason,
                                ),
                                Stop::Unserved(reason) => crate::read::unavailable(machine, reason),
                                Stop::Defect(reason) => malformed(machine, reason),
                            })?;
                        binders.push(parameter.symbol);
                        substitutions.push((parameter.symbol, *argument));
                        continue;
                    }
                    let erased_index = is_erased_value_index(typed, template, parameter);
                    let carrier = match typed.type_reference_table.type_reference(type_reference) {
                        TypeReferenceNode::Named { symbol, .. } => {
                            match typed.symbols.builtin_type_atom(*symbol) {
                                Some(symbols::BuiltinTypeAtom::Integer(carrier)) => Some(carrier),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if carrier.is_some() {
                        let expected =
                            typed
                                .primitive_type_reference(type_reference)
                                .ok_or_else(|| {
                                    unavailable("record const argument has no integer carrier")
                                })?;
                        if !scope.integer_argument_matches(typed, *argument, expected) {
                            if erased_index && is_runtime_value_argument(typed, &scope, *argument) {
                                runtime_value_argument = true;
                            } else {
                                return Err(unavailable(
                                    "record const argument does not inhabit its declared carrier",
                                ));
                            }
                        }
                    } else if erased_index && is_runtime_value_argument(typed, &scope, *argument) {
                        runtime_value_argument = true;
                    } else {
                        if !crate::source_state::canonical_const_carrier_is_supported(
                            typed,
                            type_reference,
                        ) {
                            return Err(unavailable(
                                "record const argument with an unsupported canonical carrier",
                            ));
                        }
                        let supplied = scope
                            .supplied_type_reference(typed, *argument)
                            .map_err(|reason| malformed(machine, reason))?;
                        let value = crate::source_state::canonical_const_argument_value(
                            typed,
                            supplied.reference,
                        )
                        .ok_or_else(|| {
                            unavailable("record const argument has no canonical value")
                        })?;
                        let bindings = parameters
                            .iter()
                            .zip(arguments)
                            .map(|(parameter, argument)| (parameter.symbol, *argument))
                            .collect::<Vec<_>>();
                        let expected = typed.type_identity_with_simultaneous_substitutions(
                            crate::source_state::type_identity::TypeIdentityRequest {
                                substitutions: &bindings,
                                ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                                    type_reference,
                                )
                            },
                        );
                        let boolean = matches!(typed.type_reference_table.type_reference(type_reference),
                            TypeReferenceNode::Named { symbol, .. } if typed.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::Bool));
                        let matches_carrier = if boolean {
                            value.type_name == "bool" && matches!(value.decode_encoding(), Some(application_identity::const_value::DecodedCanonicalConstValue::Boolean(_)))
                        } else {
                            typed.type_identity_text(expected).as_deref()
                                == Some(value.type_name.as_str())
                        };
                        if !matches_carrier {
                            return Err(unavailable(
                                "record const argument has another declared carrier",
                            ));
                        }
                    }
                }
                _ => {
                    return Err(unavailable(
                        "record application with unsupported parameter kinds",
                    ));
                }
            }
            if !runtime_value_argument
                && !crate::source_state::domain::index_argument_is_closed(typed, *argument)
                && !scope.admits_argument(typed, *argument)
            {
                let mut refusal = unavailable("record application with an unresolved argument");
                refusal.detail.push_str(&format!(
                    " `{}` for parameter `{}` of `{}`",
                    typed.display_type_reference_with_constraints(*argument),
                    parameter.name.as_str(),
                    template.name.as_str(),
                ));
                return Err(refusal);
            }
            if !runtime_value_argument
                && scope.region_free_type_identity(typed, *argument).is_none()
                && !(borrowed_storage && retained_regions(typed, &scope, *argument).is_some())
            {
                return Err(unavailable(
                    "record application whose reference regions are not retained",
                ));
            }
            binders.push(parameter.symbol);
            substitutions.push((parameter.symbol, *argument));
        }
        binders.sort_unstable_by_key(|binder| (binder.arena_index(), binder.generation()));
        if binders.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(malformed(
                machine,
                "record application repeats a template binder",
            ));
        }
        validate_applied_members(
            typed,
            template,
            data,
            semantic,
            &substitutions,
            machine,
            &scope,
        )?;
    } else {
        match typed.type_reference_table.type_reference(semantic) {
            TypeReferenceNode::Named { symbol, .. } if *symbol == data.symbol => {}
            // `Inner<'a>`: lifetime arguments only, one per declared binder.
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } if *base_symbol == data.symbol
                && arguments.is_empty()
                && lifetime_arguments.len() == data.lifetime_parameters.len() => {}
            _ => {
                return Err(malformed(
                    machine,
                    "record application has no retained instantiated owner",
                ));
            }
        }
    }
    Ok(SourceTypeApplication {
        reference,
        substitutions,
        scope,
    })
}

mod application_regions;
pub(in crate::read) use application_regions::{
    RetainedRegion, bind_elided_member_regions, retained_regions,
};

fn validate_applied_members(
    typed: &crate::source_state::TypedTrees,
    template: &DataDefinition,
    selected: &DataDefinition,
    reference: TypeReferenceHandle,
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    machine: MachineId,
    scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
) -> Checked<()> {
    use crate::source_state::data::{DataField, DataMember};
    // Views keep authored handles; nominal instances own fresh children.
    // Both must retain the exact source member and its selected owner.
    let has_borrow = substitutions
        .iter()
        .any(|(_, argument)| scope.region_free_type_identity(typed, *argument).is_none());
    let applied_scope = has_borrow.then(|| {
        std::sync::Arc::new(crate::source_state::SourceTypeScope {
            substitutions: substitutions.to_vec(),
            parent: Some(scope.clone()),
            rigid_parameters: Vec::new(),
        })
    });
    let same_regions = |expected, actual| {
        let Some(applied_scope) = &applied_scope else {
            return true;
        };
        let Some(expected) = retained_regions(typed, applied_scope, expected) else {
            return false;
        };
        let Some(actual) = retained_regions(typed, scope, actual) else {
            return false;
        };
        expected.len() == actual.len()
            && expected
                .iter()
                .zip(actual)
                .all(|(before, after)| match (*before, after) {
                    (RetainedRegion::Named(before), RetainedRegion::Named(after)) => {
                        before == after
                            || (before.declaration == template.symbol
                                && after.declaration == selected.symbol
                                && before.ordinal == after.ordinal)
                    }
                    (RetainedRegion::Elided(_, _), RetainedRegion::Elided(_, _)) => true,
                    _ => false,
                })
    };
    let same_field = |expected: &DataField, actual: &DataField, owner| {
        typed.data_constructor_field(reference, template.symbol, expected.symbol) == Some(actual)
            && (selected.symbol != template.symbol || expected.symbol == actual.symbol)
            && typed.symbols.symbols().nodes().is_valid(actual.symbol)
            && typed.symbols.get(actual.symbol).kind == symbols::SymbolKind::Field
            && typed.symbols.get(actual.symbol).parent == owner
            && expected.identity == actual.identity
            && expected.name == actual.name
            && expected.relevance == actual.relevance
            && typed
                .type_reference_table
                .contains_type_reference(expected.type_reference)
            && typed
                .type_reference_table
                .contains_type_reference(actual.type_reference)
            && same_regions(expected.type_reference, actual.type_reference)
            && typed.same_formed_member_type(
                expected.type_reference,
                actual.type_reference,
                substitutions,
            )
    };
    let expected = typed.data_members(template);
    let actual = typed.data_members(selected);
    if expected.len() != actual.len()
        || expected
            .iter()
            .zip(actual)
            .any(|(expected, actual)| match (expected, actual) {
                (DataMember::Field(expected), DataMember::Field(actual)) => {
                    !same_field(expected, actual, selected.symbol)
                }
                (DataMember::Variant(expected), DataMember::Variant(actual)) => {
                    let expected_fields = typed.data_payload_fields(expected);
                    let actual_fields = typed.data_payload_fields(actual);
                    typed.data_constructor_case(reference, template.symbol, expected.symbol)
                        != Some(actual)
                        || (selected.symbol == template.symbol && expected.symbol != actual.symbol)
                        || !typed.symbols.symbols().nodes().is_valid(actual.symbol)
                        || typed.symbols.get(actual.symbol).kind != symbols::SymbolKind::Variant
                        || typed.symbols.get(actual.symbol).parent != selected.symbol
                        || expected.identity != actual.identity
                        || expected.name != actual.name
                        || expected.requires_facts != actual.requires_facts
                        || expected.retired_payload_identities != actual.retired_payload_identities
                        || expected_fields.len() != actual_fields.len()
                        || expected_fields
                            .iter()
                            .zip(actual_fields)
                            .any(|(expected, field)| !same_field(expected, field, actual.symbol))
                }
                _ => true,
            })
    {
        return Err(malformed(
            machine,
            "record application changed its exact substituted member roster",
        ));
    }
    Ok(())
}

/// Both references were authenticated against this immutable typed owner.
/// Canonical type identities join aliases while the tuple retains each exact
/// template binder; a matching printed name cannot supply either association.
pub(in crate::read) fn same_application(
    typed: &crate::source_state::TypedTrees,
    left: &SourceTypeApplication,
    right: &SourceTypeApplication,
) -> bool {
    ((left.reference == right.reference && std::sync::Arc::ptr_eq(&left.scope, &right.scope))
        || left.storage_type_identity(typed) == right.storage_type_identity(typed))
        && same_substitutions(typed, left, right)
}

fn same_substitutions(
    typed: &crate::source_state::TypedTrees,
    left: &SourceTypeApplication,
    right: &SourceTypeApplication,
) -> bool {
    use crate::source_state::data::TypeParameterKind;

    if left.substitutions.len() != right.substitutions.len() {
        return false;
    }
    let Some((first, _)) = left.substitutions.first() else {
        return true;
    };
    if !typed.symbols.symbols().nodes().is_valid(*first) {
        return false;
    }
    let Some(template) = typed.unique_data_definition_by_symbol(typed.symbols.get(*first).parent)
    else {
        return false;
    };
    let parameters = typed.data_type_parameters(template);
    parameters.len() == left.substitutions.len()
        && parameters
            .iter()
            .zip(left.substitutions.iter().zip(&right.substitutions))
            .all(
                |(parameter, ((left_binder, left_argument), (right_binder, right_argument)))| {
                    if parameter.symbol != *left_binder || left_binder != right_binder {
                        return false;
                    }
                    match parameter.kind {
                        TypeParameterKind::Type => {
                            (left_argument == right_argument
                                && std::sync::Arc::ptr_eq(&left.scope, &right.scope))
                                || left.scope.type_identity(typed, *left_argument)
                                    == right.scope.type_identity(typed, *right_argument)
                        }
                        // Independent runtime-capable value indices share one
                        // storage record; their exact bound values travel as
                        // erased fields and checked obligations.
                        TypeParameterKind::Value { .. }
                            if is_erased_value_index(typed, template, parameter) =>
                        {
                            true
                        }
                        // Both source applications already checked this binder's
                        // carrier. Compare its value as an index, so evaluating a
                        // literal does not create a second record storage identity.
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                            let left = left.scope.index_identity(typed, *left_argument);
                            let right = right.scope.index_identity(typed, *right_argument);
                            left.is_some() && left == right
                        }
                        // A static machine argument is the machine it names,
                        // resolved through its enclosing application scope.
                        TypeParameterKind::Machine { .. } => {
                            let named =
                                |scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
                                 argument: &TypeReferenceHandle| {
                                    let supplied =
                                        scope.supplied_type_reference(typed, *argument).ok()?;
                                    let selected = typed
                                        .static_operand_from_type_reference(supplied.reference)
                                        .ok()?;
                                    let symbol = selected.symbol;
                                    if !typed.symbols.symbols().nodes().is_valid(symbol)
                                        || selected.application.is_some()
                                        || selected.evidence_projection.is_some()
                                        || selected.const_literal.is_some()
                                    {
                                        return None;
                                    }
                                    match typed.symbols.get(symbol).kind {
                                        symbols::SymbolKind::Machine
                                        | symbols::SymbolKind::MachineParameter
                                        | symbols::SymbolKind::TypeParameter => Some(symbol),
                                        symbols::SymbolKind::State => {
                                            let parent = typed.symbols.get(symbol).parent;
                                            if typed.symbols.symbols().nodes().is_valid(parent)
                                                && typed.symbols.get(parent).kind
                                                    == symbols::SymbolKind::Machine
                                            {
                                                Some(parent)
                                            } else {
                                                Some(symbol)
                                            }
                                        }
                                        _ => None,
                                    }
                                };
                            let left = named(&left.scope, left_argument);
                            left.is_some() && left == named(&right.scope, right_argument)
                        }
                        _ => false,
                    }
                },
            )
}

impl Program<'_> {
    pub(in crate::read) fn layout_plan(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<(usize, &crate::source_state::PlanLaidLayout)> {
        let plans = &self.shared.layout_plans;
        if plans.is_empty() {
            return None;
        }
        let reference = self
            .typed
            .type_reference_table
            .peeled_type_reference(reference);
        let identity = self.typed.normalized_type_identity(reference);
        let position = plans.partition_point(|(candidate, _)| *candidate < identity);
        let &(candidate, index) = plans.get(position)?;
        (identity == candidate).then(|| (index, &self.typed.plan_laid_layouts[index]))
    }

    pub(in crate::read) fn semantic_reference(
        &self,
        reference: TypeReferenceHandle,
        machine: MachineId,
    ) -> Checked<TypeReferenceHandle> {
        semantic_reference_with_plan(self.typed, reference, machine, || {
            self.layout_plan(reference).map(|(_, plan)| plan)
        })
    }

    pub(in crate::read) fn source_record_application(
        &self,
        data: &DataDefinition,
        reference: TypeReferenceHandle,
        semantic: TypeReferenceHandle,
        machine: MachineId,
    ) -> Checked<SourceTypeApplication> {
        checked_source_application(
            self.typed,
            data,
            reference,
            semantic,
            machine,
            self.source_scope.clone(),
            true,
            !self.mathematical,
        )
    }

    pub(in crate::read) fn record_application(
        &mut self,
        machine: MachineId,
        record: StructuralTypeId,
        reference: TypeReferenceHandle,
    ) -> Checked<()> {
        let source =
            terminal_check_tables::row(&self.record_sources, record, machine, Construct::Machine)?;
        let semantic = self.semantic_reference(reference, machine)?;
        let data = self
            .typed
            .data_application_definition(semantic)
            .or_else(|| self.typed.closed_data_definition(semantic))
            .ok_or_else(|| {
                malformed(
                    machine,
                    "record source application has no retained declaration",
                )
            })?;
        if data.symbol != source.declaration {
            return Err(malformed(
                machine,
                "record source application changed its declaration",
            ));
        }
        // A previous read of this exact occurrence in the same lexical scope
        // already checked its template, members, regions and substitutions.
        if source.application.as_ref().is_some_and(|application| {
            application.reference == reference
                && std::sync::Arc::ptr_eq(&application.scope, &self.source_scope)
        }) {
            return Ok(());
        }
        let application = self.source_record_application(data, reference, semantic, machine)?;
        if let Some(retained) = &source.application
            && !same_application(self.typed, retained, &application)
        {
            return Err(malformed(
                machine,
                "one record identity was reused for another complete application",
            ));
        }
        let source = self
            .record_sources
            .get_mut(record)
            .ok_or_else(|| malformed(machine, "record source is outside its table"))?;
        if source.application.is_none() {
            source.application = Some(application);
        }
        Ok(())
    }

    /// Retain the source declaration for each type, case and field. These
    /// declarations produced the storage; a policy's returned descriptions
    /// cannot create those links, including for empty records or cases.
    pub(crate) fn publish_source_declarations(
        &self,
        machine: MachineId,
        records: &[SourceRecordCorrespondence],
        module: &mut terminal_psi::TerminalModule,
    ) -> Checked<()> {
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| {
            for source in records {
                let position = module
                    .types
                    .structural_types
                    .binary_search_by_key(&source.record, |row| row.id)
                    .map_err(|_| malformed(machine, "source fields lost their canonical record"))?;
                let declaration = &mut module.types.structural_types[position];
                let (identity, _) =
                    crate::source_state::reflection::construction::exact_symbol_identity(
                        self.typed,
                        source.declaration,
                    )
                    .map_err(|_| {
                        malformed(machine, "canonical type lost its exact source declaration")
                    })?;
                if !declaration.declaration_identity.is_absent() {
                    return Err(malformed(
                        machine,
                        "canonical type source declaration was already published",
                    ));
                }
                declaration.declaration_identity = identities.intern(&identity);
                let shape = &mut declaration.shape;
                let original = self.data_type(machine, source.record)?;
                let source_record = terminal_check_tables::row(
                    &self.record_sources,
                    source.record,
                    machine,
                    Construct::Machine,
                )?;
                if shape.cases().len() != original.cases().len()
                    || shape.cases().len() != source_record.cases.len()
                {
                    return Err(malformed(
                        machine,
                        "canonical/source case declaration rosters differ",
                    ));
                }
                for ((case, original), (symbol, _)) in shape
                    .cases_mut()
                    .iter_mut()
                    .zip(original.cases())
                    .zip(&source_record.cases)
                {
                    if case.id != original.id || !case.declaration_identity.is_absent() {
                        return Err(malformed(
                            machine,
                            "canonical case changed its source declaration coordinate",
                        ));
                    }
                    let (identity, _) =
                        crate::source_state::reflection::construction::exact_symbol_identity(
                            self.typed, *symbol,
                        )
                        .map_err(|_| {
                            malformed(machine, "canonical case lost its exact source declaration")
                        })?;
                    case.declaration_identity = identities.intern(&identity);
                }
                let mut fields = Vec::with_capacity(source.fields.len());
                for field in &source.fields {
                    let (identity, _) =
                        crate::source_state::reflection::construction::exact_symbol_identity(
                            self.typed,
                            field.declaration,
                        )
                        .map_err(|_| {
                            malformed(machine, "canonical field lost its exact source declaration")
                        })?;
                    fields.push((field.field, identities.intern(&identity)));
                }
                fields.sort_unstable_by_key(|(field, ..)| *field);
                if fields.windows(2).any(|pair| pair[0].0 == pair[1].0)
                    || shape.fields().count() != fields.len()
                {
                    return Err(malformed(
                        machine,
                        "canonical/source field declaration rosters differ",
                    ));
                }
                for field in shape.fields_mut() {
                    let position = fields
                        .binary_search_by_key(&field.id, |(field, ..)| *field)
                        .map_err(|_| {
                            malformed(machine, "canonical field has no source declaration")
                        })?;
                    if !field.declaration_identity.is_absent() {
                        return Err(malformed(
                            machine,
                            "canonical field source declaration was already published",
                        ));
                    }
                    field.declaration_identity = fields[position].1;
                }
            }
            Ok(())
        })();
        module.identities = identities.build();
        result
    }

    /// A rule's field coordinate comes from the same source row that minted
    /// this record's fields. Matching names or positions alone would allow
    /// another record application to lend it permission.
    pub(crate) fn access_plan_regions(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
        subject: TypeReferenceHandle,
        schema: &schema_reflection::SemanticSchemaGraph,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> Checked<
        Vec<(
            schema_reflection::SchemaNodeHandle,
            Option<Vec<terminal_psi::StructuralPathSegment>>,
        )>,
    > {
        use schema_reflection::SchemaNode;
        use terminal_psi::StructuralPathSegment;
        let source =
            terminal_check_tables::row(&self.record_sources, record, machine, Construct::Machine)?;
        let declared = self.data_type(machine, record)?;
        let semantic = self.semantic_reference(subject, machine)?;
        let data = self
            .typed
            .data_application_definition(semantic)
            .or_else(|| self.typed.closed_data_definition(semantic))
            .ok_or_else(|| {
                malformed(
                    machine,
                    "access plan subject has no retained data declaration",
                )
            })?;
        let actual = checked_source_application(
            self.typed,
            data,
            subject,
            semantic,
            machine,
            self.source_scope.clone(),
            false,
            !self.mathematical,
        )?;
        let same = match &source.application {
            Some(retained) => {
                // A policy on T describes T's fields in any representation.
                // A policy on a specific storage application still names it
                // exactly. Paths below always use this actual record's field IDs.
                let reference = if semantic == subject {
                    self.semantic_reference(retained.reference, machine)?
                } else {
                    retained.reference
                };
                retained.scope.type_identity(self.typed, reference)
                    == actual.type_identity(self.typed)
                    && same_substitutions(self.typed, retained, &actual)
            }
            None => {
                actual.substitutions.is_empty()
                    && self
                        .typed
                        .type_identity_text(self.typed.normalized_type_identity(semantic))
                        .as_deref()
                        == Some(declared.identity.as_str())
            }
        };
        if data.symbol != source.declaration || !same {
            return Err(malformed(
                machine,
                "access plan subject differs from its record application",
            ));
        }
        let (owner, _) = crate::source_state::reflection::construction::exact_symbol_identity(
            self.typed,
            data.symbol,
        )
        .map_err(|_| malformed(machine, "access schema lost its subject identity"))?;
        let application = crate::source_state::reflection::construction::schema_type_identity(
            self.typed,
            subject,
            data.symbol,
        )
        .map_err(|_| malformed(machine, "access schema lost its complete type application"))?;
        if schema.declaration().owner_identity != owner
            || schema.declaration().application_identity.as_deref() != Some(application.as_str())
        {
            return Err(malformed(
                machine,
                "access schema describes another subject application",
            ));
        }
        if !member_rosters_match(declared, source) {
            return Err(malformed(machine, "record/source member rosters differ"));
        }
        let mut fields = Vec::new();
        let mut append = |symbols: &[SymbolHandle],
                          declared: &[crate::body::RecordField],
                          case: Option<(semantic_vocabulary::StructuralCaseId, &str)>|
         -> Checked<()> {
            for (symbol, field) in symbols.iter().zip(declared) {
                let (identity, _) =
                    crate::source_state::reflection::construction::exact_symbol_identity(
                        self.typed, *symbol,
                    )
                    .map_err(|_| {
                        malformed(machine, "access field lost its source declaration identity")
                    })?;
                let mut path = Vec::with_capacity(if case.is_some() { 2 } else { 1 });
                if let Some((case, _)) = case {
                    path.push(StructuralPathSegment::Case(case));
                }
                path.push(StructuralPathSegment::Field(
                    identities.intern(&field.identity),
                ));
                fields.push((
                    identity,
                    path,
                    case.map(|(_, identity)| identity.to_owned()),
                ));
            }
            Ok(())
        };
        append(&source.fields, declared.fields(), None)?;
        for ((symbol, symbols), case) in source.cases.iter().zip(declared.cases()) {
            let (identity, _) =
                crate::source_state::reflection::construction::exact_symbol_identity(
                    self.typed, *symbol,
                )
                .map_err(|_| {
                    malformed(machine, "access case lost its source declaration identity")
                })?;
            append(symbols, &case.fields, Some((case.id, &identity)))?;
        }
        fields.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        if fields.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(malformed(
                machine,
                "access fields repeat a source declaration",
            ));
        }
        let governed = schema.governed_fields().map_err(|_| {
            malformed(
                machine,
                "access schema has no complete subject field roster",
            )
        })?;
        let mut regions = Vec::with_capacity(governed.len() + 1);
        regions.push((schema.root(), Some(Vec::new())));
        for (node, field) in governed {
            let index = fields
                .binary_search_by(|candidate| candidate.0.cmp(&field.member_identity))
                .map_err(|_| malformed(machine, "access schema field belongs to another record"))?;
            let (_, path, case_identity) = &fields[index];
            match (case_identity, schema.node(field.owner_case)) {
                (Some(identity), SchemaNode::Case(case))
                    if field.owner_case.is_valid() && identity == &case.member_identity => {}
                (None, _) if !field.owner_case.is_valid() => {}
                _ => {
                    return Err(malformed(
                        machine,
                        "access schema field belongs to another case declaration",
                    ));
                }
            }
            regions.push((node, (!field.erased).then(|| path.clone())));
        }
        regions.sort_unstable_by_key(|(node, _)| *node);
        Ok(regions)
    }

    // Collection values carry their borrow regions separately. A physical view
    // row may be shared by values from different binders, but its access,
    // element type and qualifications must still match this source occurrence.
    fn sequence_element_matches(
        &self,
        machine: MachineId,
        owner: SymbolHandle,
        mut source: SourceTypeApplication,
        mut element: StructuralTypeId,
        mut qualification: crate::body::Qualification,
    ) -> Checked<bool> {
        for _ in 0..self.records.len() {
            let Some(row) = self.records.get(element) else {
                return Ok(false);
            };
            let Some(view) =
                crate::read::source_views::source_view(self.typed, source.clone(), owner, machine)?
            else {
                if !qualification.is_none() {
                    source.reference = self
                        .typed
                        .type_reference_table
                        .unconstrained_type_reference(source.reference);
                }
                let expected = self
                    .typed
                    .type_identity_text(source.type_identity(self.typed));
                return Ok(expected.is_some_and(|identity| {
                    let constant_owner = self
                        .record_sources
                        .get(element)
                        .and_then(|source| source.constant_input_owner);
                    crate::read::places::storage_identity_for_inputs(identity, constant_owner)
                        == row.identity
                }));
            };
            match view.kind {
                crate::read::source_views::SourceViewKind::Bytes(bytes) => {
                    let domains = bytes
                        .domains
                        .iter()
                        .try_fold(crate::body::DomainSet::EMPTY, |set, &domain| {
                            set.with(domain)
                        });
                    return Ok(
                        row.shape == crate::StorageShape::ByteSequence(bytes.carrier)
                            && qualification.policy.is_none()
                            && domains == Some(qualification.domains),
                    );
                }
                crate::read::source_views::SourceViewKind::Elements(elements) => {
                    let crate::StorageShape::ElementView {
                        element: nested,
                        qualification: nested_qualification,
                        access,
                    } = row.shape
                    else {
                        return Ok(false);
                    };
                    if !qualification.is_none() || access != elements.access {
                        return Ok(false);
                    }
                    source = view.slice.element;
                    element = nested;
                    qualification = nested_qualification;
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn source_record_correspondence(
        &self,
        machine: MachineId,
    ) -> Checked<Vec<SourceRecordCorrespondence>> {
        if self.records.len() != self.record_sources.len() {
            return Err(malformed(machine, "record/source catalogs differ"));
        }
        let mut found = Vec::new();
        for (record, declaration) in self.records.iter() {
            let source = terminal_check_tables::row(
                &self.record_sources,
                record,
                machine,
                Construct::Machine,
            )?;
            if self
                .witness_index(source.declaration)
                .is_ok_and(|index| self.package_witnesses[index].1 == record)
            {
                let reference = source
                    .application
                    .as_ref()
                    .ok_or_else(|| {
                        malformed(machine, "abstract package referent lost its source type")
                    })?
                    .reference;
                if !matches!(declaration.shape, crate::StorageShape::Opaque)
                    || self.typed.package_qualified_type_identity_text(reference)
                        != declaration.identity
                    || self
                        .typed
                        .type_reference_table
                        .type_reference(reference)
                        .as_named_symbol()
                        != Some(source.declaration)
                {
                    return Err(malformed(
                        machine,
                        "abstract package referent changed its binder",
                    ));
                }
                continue;
            }
            if let crate::StorageShape::TypeParameter(rigid) = declaration.shape {
                let retained = self
                    .rigid_storage
                    .get(rigid.0 as usize)
                    .and_then(Option::as_ref)
                    .filter(|parameter| parameter.rigid == rigid && parameter.storage == record)
                    .ok_or_else(|| {
                        malformed(machine, "symbolic storage lost its original binder")
                    })?;
                let application = source
                    .application
                    .as_ref()
                    .ok_or_else(|| malformed(machine, "symbolic storage lost its source type"))?;
                if retained.declaration != source.declaration
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                    || self
                        .typed
                        .package_qualified_type_identity_text(application.reference)
                        != declaration.identity
                    || self
                        .typed
                        .type_reference_table
                        .type_reference(application.reference)
                        .as_named_symbol()
                        != Some(source.declaration)
                {
                    return Err(malformed(
                        machine,
                        "symbolic storage changed its declaring type parameter",
                    ));
                }
                continue;
            }
            if self.is_access_projection_record(record) {
                continue;
            }
            if let crate::StorageShape::ByteSequence(_) = declaration.shape {
                if !crate::read::bytes::byte_record_source_matches(
                    self.typed,
                    machine,
                    declaration,
                    source,
                )? {
                    return Err(malformed(
                        machine,
                        "byte storage has nominal or invalid source custody",
                    ));
                }
                // A literal defines its own claim-free structural byte type.
                // Its source and contents stay on the establishment operation;
                // neither that type nor a source view mints a nominal schema.
                continue;
            }
            if let crate::StorageShape::Reference { referent, access } = declaration.shape {
                let application = source.application.as_ref().ok_or_else(|| {
                    malformed(
                        machine,
                        "reference storage has no retained source occurrence",
                    )
                })?;
                let table = &self.typed.type_reference_table;
                if !table.contains_type_reference(application.reference) {
                    return Err(malformed(machine, "reference source type is unavailable"));
                }
                let TypeReferenceNode::Reference {
                    referee,
                    access: source_access,
                    ..
                } = table.type_reference(application.reference)
                else {
                    return Err(malformed(
                        machine,
                        "reference source has another type constructor",
                    ));
                };
                let expected_access = match source_access {
                    language_core::ReferenceAccess::Shared => {
                        terminal_psi::StructuralAccess::SharedBorrow
                    }
                    language_core::ReferenceAccess::Mutable => {
                        terminal_psi::StructuralAccess::MutableBorrow
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        terminal_psi::StructuralAccess::WriteOnlyBorrow
                    }
                };
                let scalar = self.records.get(referent).is_some_and(|record| {
                    matches!(record.shape, crate::StorageShape::PrimitiveScalar { .. })
                });
                let identity = |scope: &crate::source_state::SourceTypeScope, reference| {
                    reference_storage_identity(self.typed, scope, reference, scalar)
                };
                if expected_access != access
                    || source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                {
                    return Err(malformed(
                        machine,
                        "reference storage disagrees with its declared access or source metadata",
                    ));
                }
                let reference_identity =
                    identity(&application.scope, application.reference).map(|identity| {
                        crate::read::places::storage_identity_for_inputs(
                            identity,
                            source.constant_input_owner,
                        )
                    });
                if reference_identity.as_deref() != Some(declaration.identity.as_str()) {
                    let mut refusal =
                        malformed(machine, "reference storage has another declared type");
                    refusal.detail.push_str(&format!(
                        " (source {reference_identity:?}, storage {:?})",
                        declaration.identity,
                    ));
                    return Err(refusal);
                }
                let expected = identity(&application.scope, *referee);
                let referent_record = self
                    .access_view_for_carrier(referent)
                    .map_or(referent, |view| view.layout_record);
                let actual = self
                    .record_sources
                    .get(referent_record)
                    .and_then(|source| source.application.as_ref())
                    .and_then(|source| identity(&source.scope, source.reference));
                if actual.is_none() || actual != expected {
                    let mut refusal = malformed(
                        machine,
                        "reference and its referent have different source types",
                    );
                    refusal.detail.push_str(&format!(
                        " (reference {:?}, expected referent {expected:?}, retained referent {actual:?})",
                        declaration.identity,
                    ));
                    return Err(refusal);
                }
                continue;
            }
            if let crate::StorageShape::ElementView {
                element,
                qualification,
                access,
            } = declaration.shape
            {
                let application = source.application.as_ref().ok_or_else(|| {
                    malformed(machine, "sequence storage has no retained source type")
                })?;
                let Some(view) = crate::read::source_views::source_view(
                    self.typed,
                    application.clone(),
                    source.region_owner,
                    machine,
                )?
                else {
                    return Err(malformed(
                        machine,
                        "sequence storage has no exact source view declaration",
                    ));
                };
                let crate::read::source_views::SourceViewKind::Elements(elements) = view.kind
                else {
                    return Err(malformed(
                        machine,
                        "sequence storage changes its source view carrier",
                    ));
                };
                let (source_access, identity) = (
                    elements.access,
                    crate::read::places::storage_identity_for_inputs(
                        elements.identity,
                        source.constant_input_owner,
                    ),
                );
                if source_access != access
                    || identity != declaration.identity
                    || source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                {
                    return Err(malformed(
                        machine,
                        "sequence storage disagrees with its declared type or access",
                    ));
                }
                if !self.sequence_element_matches(
                    machine,
                    source.region_owner,
                    view.slice.element,
                    element,
                    qualification,
                )? {
                    return Err(malformed(
                        machine,
                        "sequence element has another source type",
                    ));
                }
                continue;
            }
            if matches!(
                declaration.shape,
                crate::StorageShape::FixedArray { .. }
                    | crate::StorageShape::PrimitiveScalar { .. }
                    | crate::StorageShape::AtomicCell(_)
            ) {
                // These physical shapes have no nominal declaration or
                // field schema; a builtin atomic cell such as `AtomicU32`
                // is one too. Their actual type reference is retained,
                // but cannot mint nominal source authority.
                if source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !source.application.as_ref().is_some_and(|application| {
                        self.typed
                            .type_reference_table
                            .contains_type_reference(application.reference)
                            && application.substitutions.is_empty()
                    })
                {
                    return Err(malformed(
                        machine,
                        "physical array storage has nominal or missing source custody",
                    ));
                }
                continue;
            }
            let mut retained = correspondence(record, declaration, source, machine)?;
            if let Some(storage) = source
                .application
                .as_ref()
                .and_then(|application| self.typed.layout_storage_arguments(application.reference))
            {
                retained.policy = self
                    .typed
                    .static_operand_from_type_reference(storage.policy)
                    .map_err(|reason| malformed(machine, reason))?
                    .symbol;
            }
            if let Some((ordinal, plan)) = source
                .application
                .as_ref()
                .and_then(|application| self.layout_plan(application.reference))
            {
                let ordinal = u32::try_from(ordinal)
                    .map_err(|_| malformed(machine, "source layout coordinate overflows"))?;
                let crate::source_state::PlanLaidRealizations::TargetInputs(span) =
                    plan.realizations
                else {
                    return Err(refuse_at(
                        machine,
                        Unserved::Type("source layout without its target input roster"),
                    ));
                };
                let members = self
                    .typed
                    .plan_laid_target_layouts
                    .span(span)
                    .ok_or_else(|| malformed(machine, "source layout members are unavailable"))?;
                retained.schema = plan.schema_symbol;
                if retained.policy != plan.policy_symbol {
                    return Err(malformed(
                        machine,
                        "source layout changed its selected policy",
                    ));
                }
                retained.layout = Some(crate::source_state::SourceLayoutPlanCoordinate {
                    ordinal,
                    application: plan.application,
                });
                retained.realizations = span
                    .handles()
                    .zip(members)
                    .map(|(handle, member)| {
                        crate::source_state::SourceLayoutRealizationCoordinate {
                            target: member.target.as_str().to_owned(),
                            member: handle,
                        }
                    })
                    .collect();
                retained
                    .realizations
                    .sort_unstable_by(|left, right| left.target.cmp(&right.target));
            }
            found.push(retained);
        }
        Ok(found)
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

fn member_rosters_match(declaration: &RecordType, source: &RecordSource) -> bool {
    source.fields.len() == declaration.fields().len()
        && source.erased.len() == declaration.erased.len()
        && source.cases.len() == declaration.cases().len()
        && source
            .cases
            .iter()
            .zip(declaration.cases())
            .all(|((_, fields), case)| fields.len() == case.fields.len())
}

fn correspondence(
    record: StructuralTypeId,
    declaration: &RecordType,
    source: &RecordSource,
    machine: MachineId,
) -> Checked<SourceRecordCorrespondence> {
    // A declaration nothing names as a type has no occurrence to retain
    // (`data Unused { .. }` in a judged source). `record_definition` reads
    // one only for a declaration with no type parameter that is no generic
    // instance, so the declaration alone identifies the record.
    let application = source.application.clone();
    if !member_rosters_match(declaration, source) {
        return Err(malformed(machine, "record/source member rosters differ"));
    }
    let mut fields = Vec::new();
    let mut append =
        |declared: &[crate::body::RecordField], symbols: &[SymbolHandle]| -> Checked<()> {
            for (field, symbol) in declared.iter().zip(symbols) {
                if !symbol.is_valid() {
                    return Err(malformed(machine, "record field has no declaration"));
                }
                fields.push(SourceFieldCorrespondence {
                    field: field.id,
                    declaration: *symbol,
                    schema: *symbol,
                });
            }
            Ok(())
        };
    append(declaration.fields(), &source.fields)?;
    for (case, (symbol, symbols)) in declaration.cases().iter().zip(&source.cases) {
        if !symbol.is_valid() {
            return Err(malformed(machine, "record case has no declaration"));
        }
        append(&case.fields, symbols)?;
    }
    // An erased field's row is a declaration too, with no storage.
    for (field, symbol) in declaration.erased.iter().zip(&source.erased) {
        if !symbol.is_valid() {
            return Err(malformed(machine, "record field has no declaration"));
        }
        fields.push(SourceFieldCorrespondence {
            field: field.id,
            declaration: *symbol,
            schema: *symbol,
        });
    }
    let cleanup = match (source.cleanup, declaration.cleanup.as_ref()) {
        (None, None) => None,
        (Some(selection), Some(target)) => Some(crate::source_state::SourceRecordCleanup {
            selection,
            target: target.machine,
        }),
        _ => {
            return Err(malformed(
                machine,
                "record cleanup lost its exact source choice",
            ));
        }
    };
    Ok(SourceRecordCorrespondence {
        record,
        declaration: source.declaration,
        application,
        cleanup,
        storage_identity: declaration.identity.clone(),
        schema: source.declaration,
        // These are the declaration's fields. The source owner attaches any
        // evaluated layout and its exact coordinates before returning the row.
        policy: SymbolHandle::invalid(),
        layout: None,
        fields,
        realizations: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{RecordField, ValueType};
    use arena::{Handle, HandleSpan};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};

    fn machine() -> MachineId {
        MachineId::new(1).unwrap()
    }
    fn symbol(raw: u32) -> SymbolHandle {
        SymbolHandle::from_parts(raw, 1)
    }

    fn application_fixture() -> (
        crate::source_state::TypedTrees,
        DataDefinition,
        TypeReferenceHandle,
        TypeReferenceHandle,
    ) {
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut declarations = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Storage")),
                (SymbolKind::Module, SymbolNameRef::Static("other")),
            ],
        ));
        let owner = declarations.next().unwrap();
        let other_module = declarations.next().unwrap();
        let other_owner = SymbolTableBuilder::child_handles(builder.insert_children(
            other_module,
            [(SymbolKind::Data, SymbolNameRef::Static("Storage"))],
        ))
        .next()
        .unwrap();
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let data = DataDefinition {
            symbol: owner,
            name: "Storage".into(),
            ..Default::default()
        };
        let reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: data.symbol,
            name: data.name.clone(),
        });
        let other_reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: other_owner,
            name: data.name.clone(),
        });
        typed.push_data_definition(data.clone());
        typed.push_data_definition(DataDefinition {
            symbol: other_owner,
            ..data.clone()
        });
        (typed, data, reference, other_reference)
    }

    #[test]
    fn an_application_retains_its_source_reference_and_proven_empty_bindings() {
        let (typed, data, reference, _) = application_fixture();
        let application = source_application(&typed, &data, reference, machine()).unwrap();
        assert_eq!(application.reference, reference);
        assert!(application.substitutions.is_empty());
    }

    #[test]
    fn missing_wrong_owner_and_unbound_applications_do_not_gain_identities() {
        let (typed, mut data, reference, other) = application_fixture();
        assert!(
            source_application(&typed, &data, TypeReferenceHandle::invalid(), machine()).is_err()
        );
        let wrong_owner = source_application(&typed, &data, other, machine()).unwrap_err();
        assert_eq!(wrong_owner.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            wrong_owner.detail,
            "record application selects another retained declaration"
        );
        data.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
        assert!(
            source_application(&typed, &data, reference, machine()).is_err(),
            "missing substitutions are not empty substitutions"
        );
    }

    fn record_fixture() -> (RecordType, RecordSource) {
        let (_, data, reference, _) = application_fixture();
        let scalar = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        ));
        let declaration = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity: "source-owned-storage".into(),
            shape: crate::StorageShape::Record(vec![
                RecordField {
                    id: StructuralFieldId::new(3).unwrap(),
                    identity: "first".into(),
                    value_type: scalar,
                    byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                },
                RecordField {
                    id: StructuralFieldId::new(7).unwrap(),
                    identity: "second".into(),
                    value_type: scalar,
                    byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                },
            ]),
            requires: Vec::new(),
            authored_layout: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner: None,
            declaration: data.symbol,
            cleanup: None,
            application: Some(SourceTypeApplication {
                reference,
                substitutions: Vec::new(),
                scope: Default::default(),
            }),
            region_owner: SymbolHandle::invalid(),
            fields: vec![symbol(4), symbol(9)],
            cases: Vec::new(),
            erased: Vec::new(),
        };
        (declaration, source)
    }

    #[test]
    fn natural_storage_retains_exact_field_ids_and_source_schema() {
        let (declaration, source) = record_fixture();
        let output = correspondence(
            StructuralTypeId::new(2).unwrap(),
            &declaration,
            &source,
            machine(),
        )
        .unwrap();
        assert_eq!(output.declaration, source.declaration);
        assert_eq!(output.schema, source.declaration);
        assert_eq!(output.storage_identity, declaration.identity);
        assert_eq!(
            output
                .fields
                .iter()
                .map(|f| (f.field.get(), f.declaration, f.schema))
                .collect::<Vec<_>>(),
            vec![(3, symbol(4), symbol(4)), (7, symbol(9), symbol(9))]
        );
    }

    #[test]
    fn export_keeps_an_unnamed_declaration_and_refuses_truncated_field_rosters() {
        let (declaration, mut source) = record_fixture();
        let application = source.application.take();
        let unnamed = correspondence(
            StructuralTypeId::new(2).unwrap(),
            &declaration,
            &source,
            machine(),
        )
        .unwrap();
        assert_eq!(unnamed.declaration, source.declaration);
        assert_eq!(unnamed.application, None);
        source.application = application;
        source.fields.pop();
        assert_eq!(
            correspondence(
                StructuralTypeId::new(2).unwrap(),
                &declaration,
                &source,
                machine()
            )
            .unwrap_err()
            .reason,
            RefusalReason::ForeignIdentity
        );
    }
    /// Deliberately supplied rows challenge the receiving owner here. The
    /// parsed-source controls cover the real producer rather than this fixture.
    struct AppliedFixture {
        typed: crate::source_state::TypedTrees,
        template: DataDefinition,
        parameter: SymbolHandle,
        u32_type: TypeReferenceHandle,
        u64_type: TypeReferenceHandle,
    }

    impl AppliedFixture {
        fn new(bounds: crate::source_state::data::DataProperties) -> Self {
            use crate::source_inputs::SourceMap;
            use crate::source_state::data::{DataField, DataMember, DataVariant, TypeParameter};
            use crate::source_symbols::SymbolTableBuilder;
            use semantic_vocabulary::PackageKeyIdentity;
            use source_admission::SourceOrigin;
            use source_text::{SourceSpan, Span};
            use std::{path::PathBuf, sync::Arc};
            use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
            let text = "Container T None Some value";
            let mut sources = SourceMap::default();
            let source = sources
                .add_with_metadata(
                    PathBuf::from("application.omg"),
                    text.into(),
                    PathBuf::from("package"),
                    PackageKeyIdentity::from_digest([42; 32]),
                    SourceOrigin::User,
                )
                .source_id;
            let token = |name: &str| {
                let start = text.find(name).unwrap();
                SymbolNameRef::Source(SourceSpan::new(
                    source,
                    Span::new(start, start + name.len()),
                ))
            };
            let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let mut builtins = SymbolTableBuilder::child_handles(
                builder.insert_children(
                    root,
                    crate::source_symbols::builtin_type_symbols()
                        .into_iter()
                        .chain([(SymbolKind::Data, token("Container"))]),
                ),
            )
            .collect::<Vec<_>>();
            let owner = builtins.pop().unwrap();
            let children = SymbolTableBuilder::child_handles(builder.insert_children(
                owner,
                [
                    (SymbolKind::TypeParameter, token("T")),
                    (SymbolKind::Variant, token("None")),
                    (SymbolKind::Variant, token("Some")),
                ],
            ))
            .collect::<Vec<_>>();
            let field = SymbolTableBuilder::child_handles(
                builder.insert_children(children[2], [(SymbolKind::Field, token("value"))]),
            )
            .next()
            .unwrap();
            let mut typed = crate::source_state::TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let reference = |typed: &mut crate::source_state::TypedTrees, symbol, name: &str| {
                typed.type_reference_table.insert(TypeReferenceNode::Named {
                    symbol,
                    name: name.into(),
                })
            };
            let u32_type = reference(
                &mut typed,
                builtins[BuiltinTypeAtom::Integer(
                    numerics::integer_carrier::FixedInteger::unsigned(32),
                )
                .ordinal()],
                "u32",
            );
            let u64_type = reference(&mut typed, builtins[BuiltinTypeAtom::U64.ordinal()], "u64");
            let formal = reference(&mut typed, children[0], "T");
            let parameters = typed.data_type_parameters.insert_many([TypeParameter {
                symbol: children[0],
                name: "T".into(),
                bounds,
                ..Default::default()
            }]);
            let payload = typed.data_payload_fields.insert_many([DataField {
                symbol: field,
                identity: Some(0),
                name: "value".into(),
                type_reference: formal,
                ..Default::default()
            }]);
            let members = typed.data_members.insert_many([
                DataMember::Variant(DataVariant {
                    symbol: children[1],
                    name: "None".into(),
                    identity: Some(0),
                    ..Default::default()
                }),
                DataMember::Variant(DataVariant {
                    symbol: children[2],
                    name: "Some".into(),
                    identity: Some(1),
                    payload,
                    ..Default::default()
                }),
            ]);
            let template = DataDefinition {
                symbol: owner,
                name: "Container".into(),
                type_parameters: parameters,
                members,
                ..Default::default()
            };
            typed.push_data_definition(template.clone());
            Self {
                typed,
                template,
                parameter: children[0],
                u32_type,
                u64_type,
            }
        }

        fn apply(
            &mut self,
            argument: TypeReferenceHandle,
            field_type: TypeReferenceHandle,
        ) -> TypeReferenceHandle {
            use crate::source_state::data::DataMember;
            let arguments = self
                .typed
                .type_reference_table
                .insert_type_reference_handles([argument]);
            let reference = self
                .typed
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: self.template.symbol,
                    base_name: "Container".into(),
                    lifetime_arguments: Vec::new(),
                    arguments,
                });
            let mut members = self.typed.data_members(&self.template).to_vec();
            let DataMember::Variant(case) = &mut members[1] else {
                panic!("Some case");
            };
            let mut payload = self.typed.data_payload_fields(case).to_vec();
            payload[0].type_reference = field_type;
            case.payload = self.typed.data_payload_fields.insert_many(payload);
            let mut selected = self.template.clone();
            selected.type_parameters = HandleSpan::empty();
            selected.generic_instance = Some(reference);
            selected.members = self.typed.data_members.insert_many(members);
            self.typed
                .retain_data_application_definition(reference, selected, true);
            reference
        }
    }

    #[test]
    fn const_applications_share_identity_after_literal_evaluation() {
        use crate::source_state::{data::TypeParameterKind, expression::ExpressionNode};

        let mut fixture = AppliedFixture::new(Default::default());
        fixture
            .typed
            .data_type_parameters
            .get_mut(fixture.template.type_parameters.start())
            .kind = TypeParameterKind::Const {
            type_reference: fixture.u64_type,
        };
        let crate::source_state::data::DataMember::Variant(case) =
            &fixture.typed.data_members(&fixture.template)[1]
        else {
            panic!("Some case")
        };
        let payload = case.payload.start();
        fixture
            .typed
            .data_payload_fields
            .get_mut(payload)
            .type_reference = fixture.u64_type;
        let literal = fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: "4".into(),
            });
        let expression = fixture
            .typed
            .expression_table
            .insert(ExpressionNode::Integer(
                numeric_literals::IntegerLiteral::from_value(4),
            ));
        let evaluated = fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(expression));
        let different = fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: "5".into(),
            });
        let first = fixture.apply(literal, fixture.u64_type);
        let second = fixture.apply(evaluated, fixture.u64_type);
        let third = fixture.apply(different, fixture.u64_type);
        let application = |reference| {
            source_application(
                &fixture.typed,
                fixture.typed.closed_data_definition(reference).unwrap(),
                reference,
                machine(),
            )
            .unwrap()
        };
        let first_application = application(first);
        let second_application = application(second);
        assert!(same_application(
            &fixture.typed,
            &first_application,
            &second_application
        ));
        assert!(!same_application(
            &fixture.typed,
            &first_application,
            &application(third)
        ));
        let mut program = Program::new(&fixture.typed, false);
        assert_eq!(
            program.record_at(machine(), first).unwrap(),
            program.record_at(machine(), second).unwrap()
        );
        assert_ne!(
            program.record_at(machine(), first).unwrap(),
            program.record_at(machine(), third).unwrap()
        );
    }

    #[test]
    fn nested_record_application_keeps_the_region_owner_at_each_borrow() {
        use crate::source_state::type_identity::LifetimeParameterIdentity;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        let mut fixture = AppliedFixture::new(Default::default());
        let typed = &mut fixture.typed;
        let root = typed.symbols.get(fixture.template.symbol).parent;
        let mut owners = SymbolTableBuilder::child_handles(typed.symbols.append_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Left")),
                (SymbolKind::Data, SymbolNameRef::Static("Right")),
            ],
        ));
        let left = owners.next().unwrap();
        let right = owners.next().unwrap();
        let mut borrow = |owner| {
            typed.push_data_definition(DataDefinition {
                symbol: owner,
                name: typed.symbols.name(owner).into(),
                lifetime_parameters: vec!["value".into()],
                ..Default::default()
            });
            let reference = typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: fixture.u32_type,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some("value".into()),
                });
            typed
                .type_reference_table
                .retain_operand_lifetime_owner(reference, owner)
                .unwrap();
            reference
        };
        let first = borrow(left);
        let second = borrow(right);
        fixture
            .typed
            .type_reference_table
            .retain_operand_lifetimes(first, [LifetimeParameterIdentity::default()])
            .unwrap();
        let nested = fixture.apply(first, first);
        let pair = fixture.apply(nested, nested);
        let expected = vec![RetainedRegion::Named(LifetimeParameterIdentity {
            declaration: left,
            ordinal: 0,
        })];
        assert_eq!(
            retained_regions(&fixture.typed, &Default::default(), pair),
            Some(expected)
        );
        let wrong = fixture.apply(first, second);
        let data = fixture.typed.data_application_definition(wrong).unwrap();
        let program = Program::new(&fixture.typed, false);
        let semantic = program.semantic_reference(wrong, machine()).unwrap();
        let refusal = program
            .source_record_application(data, wrong, semantic, machine())
            .unwrap_err();
        assert!(
            refusal.detail.contains("substituted member roster"),
            "{refusal:?}"
        );
        // Identical names in different declarations cannot replace each
        // other's binder, even when one is supplied as a resolved witness.
        fixture
            .typed
            .type_reference_table
            .retain_operand_lifetimes(
                first,
                [LifetimeParameterIdentity {
                    declaration: right,
                    ordinal: 0,
                }],
            )
            .unwrap();
        assert!(retained_regions(&fixture.typed, &Default::default(), first).is_none());
    }

    #[test]
    fn complete_applications_separate_arguments_and_allow_finite_nesting() {
        let mut fixture = AppliedFixture::new(Default::default());
        let first = fixture.apply(fixture.u32_type, fixture.u32_type);
        let second = fixture.apply(fixture.u64_type, fixture.u64_type);
        let nested = fixture.apply(second, second);
        let alias = fixture.apply(fixture.u64_type, fixture.u64_type);
        let mut program = Program::new(&fixture.typed, false);
        let ValueType::Record(first_record, _, _) = program.record_at(machine(), first).unwrap()
        else {
            panic!("record");
        };
        let ValueType::Record(second_record, _, _) = program.record_at(machine(), second).unwrap()
        else {
            panic!("record");
        };
        let ValueType::Record(nested_record, _, _) = program.record_at(machine(), nested).unwrap()
        else {
            panic!("record");
        };
        assert_ne!(first_record, second_record);
        assert_ne!(nested_record, second_record);
        assert_eq!(
            program.record_at(machine(), alias).unwrap(),
            ValueType::record(second_record)
        );
        let source = program.record_sources.get(second_record).unwrap();
        assert_eq!(source.application.as_ref().unwrap().reference, second);
        assert_eq!(
            source.application.as_ref().unwrap().substitutions,
            [(fixture.parameter, fixture.u64_type)]
        );
        assert_eq!(
            program.records.get(nested_record).unwrap().cases()[1].fields[0].value_type,
            ValueType::record(second_record)
        );
        assert_eq!(
            program
                .source_record_correspondence(machine())
                .unwrap()
                .len(),
            3
        );
    }

    #[test]
    fn a_closed_marker_cannot_authorize_the_wrong_substituted_payload() {
        let mut fixture = AppliedFixture::new(Default::default());
        let wrong = fixture.apply(fixture.u64_type, fixture.u32_type);
        let mut program = Program::new(&fixture.typed, false);
        let refusal = program.record_at(machine(), wrong).unwrap_err();
        assert!(
            refusal.detail.contains("substituted member roster"),
            "{refusal:?}"
        );
        let valid = fixture.apply(fixture.u64_type, fixture.u64_type);
        let original = fixture.typed.closed_data_definition(valid).unwrap().clone();
        let mut forged = original.clone();
        let mut members = fixture.typed.data_members(&forged).to_vec();
        let crate::source_state::data::DataMember::Variant(some) = &mut members[1] else {
            panic!("the retained Some case");
        };
        let replacement = crate::source_symbols::SymbolTableBuilder::child_handles(
            fixture.typed.symbols.append_children(
                some.symbol,
                [(
                    symbols::SymbolKind::Field,
                    symbols::SymbolNameRef::Static("value"),
                )],
            ),
        )
        .next()
        .unwrap();
        let mut fields = fixture.typed.data_payload_fields(some).to_vec();
        assert_ne!(fields[0].symbol, replacement);
        fields[0].symbol = replacement;
        some.payload = fixture.typed.data_payload_fields.insert_many(fields);
        forged.members = fixture.typed.data_members.insert_many(members);
        fixture
            .typed
            .retain_data_application_definition(valid, forged, true);
        let mut program = Program::new(&fixture.typed, false);
        let refusal = program.record_at(machine(), valid).unwrap_err();
        assert!(
            refusal.detail.contains("substituted member roster"),
            "{refusal:?}"
        );
        let mut false_copy = original;
        false_copy.properties.multiplicity = language_core::Multiplicity::Unrestricted;
        fixture
            .typed
            .retain_data_application_definition(valid, false_copy, true);
        let mut program = Program::new(&fixture.typed, false);
        let refusal = program.record_at(machine(), valid).unwrap_err();
        assert!(
            refusal.detail.contains("storage obligations"),
            "{refusal:?}"
        );
        let unretained_named =
            fixture
                .typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: fixture.u64_type,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some("missing".into()),
                });
        let unretained_application = fixture.apply(unretained_named, unretained_named);
        let mut program = Program::new(&fixture.typed, false);
        let refusal = program
            .record_at(machine(), unretained_application)
            .unwrap_err();
        assert!(
            refusal
                .detail
                .contains("reference regions are not retained"),
            "{refusal:?}"
        );
        let borrowed = fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: fixture.u64_type,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let reference_application = fixture.apply(borrowed, borrowed);
        let mut program = Program::new(&fixture.typed, false);
        program.elision = crate::read::regions::Elision::Members;
        let refusal = program
            .record_at(machine(), reference_application)
            .unwrap_err();
        assert!(
            refusal
                .detail
                .contains("data field that elides a view's lifetime"),
            "{refusal:?}"
        );
        let formal = fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: "T".into(),
            });
        let open = fixture.apply(formal, formal);
        let mut program = Program::new(&fixture.typed, false);
        // An ambient interpretation of T cannot close the source tuple.
        program.scope.push((
            fixture.parameter,
            ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
        ));
        let refusal = program.record_at(machine(), open).unwrap_err();
        assert!(
            refusal
                .detail
                .contains("unresolved argument `T` for parameter `T` of `Container`"),
            "{refusal:?}"
        );
    }

    #[test]
    fn a_closed_record_checks_the_stored_multiplicity_of_its_argument() {
        use language_core::Multiplicity;
        for (bound, accepted) in [
            (Multiplicity::Unrestricted, true),
            (Multiplicity::Linear, false),
        ] {
            let mut fixture = AppliedFixture::new(crate::source_state::data::DataProperties {
                multiplicity: bound,
            });
            let constrained = fixture.apply(fixture.u64_type, fixture.u64_type);
            let mut program = Program::new(&fixture.typed, false);
            let result = program.record_at(machine(), constrained);
            if accepted {
                result.unwrap();
            } else {
                assert!(
                    result
                        .unwrap_err()
                        .detail
                        .contains("binder requires `[linear]`")
                );
            }
        }
    }

    #[test]
    fn an_application_cannot_replace_its_declared_predicate() {
        use crate::source_state::{domain::ProofFact, expression::ExpressionNode};
        let mut fixture = AppliedFixture::new(Default::default());
        let reference = fixture.apply(fixture.u64_type, fixture.u64_type);
        let expression = fixture
            .typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));
        let mut forged = fixture
            .typed
            .data_application_definition(reference)
            .unwrap()
            .clone();
        forged.requires_facts = fixture
            .typed
            .proof_facts
            .insert_many([ProofFact::Expression(expression)]);
        fixture
            .typed
            .retain_data_application_definition(reference, forged, true);
        let mut program = Program::new(&fixture.typed, false);
        let refusal = program.record_at(machine(), reference).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "record application changed its declaration's storage obligations"
        );
    }
}
