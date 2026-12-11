//! Source type-application validation, member checking, and substitution equality.

use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use super::application_regions::{RetainedRegion, retained_regions};
use super::{
    SelectedMachine, check_record_operations, malformed, selected_sampler,
    semantic_reference_with_plan,
};
use crate::Unserved;
use crate::read::refuse_at;
use crate::source_state::SourceTypeApplication;
use crate::source_state::data::DataDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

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

/// Returns true when a supplied integer-const argument definitively violates
/// its parameter's carrier (out-of-range literal, wrong primitive kind, or
/// non-value type), as opposed to an open or unimplemented const expression.
fn is_definitive_integer_carrier_mismatch(
    typed: &crate::source_state::TypedTrees,
    scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
    argument: TypeReferenceHandle,
) -> bool {
    use crate::source_state::expression::ExpressionNode;
    let Ok(supplied) = scope.supplied_type_reference(typed, argument) else {
        return false;
    };
    if typed
        .static_const_literal_from_type_reference(supplied.reference)
        .is_some()
    {
        return true;
    }
    match typed
        .type_reference_table
        .type_reference(supplied.reference)
    {
        TypeReferenceNode::ConstExpression(expr) => {
            typed.expression_table.expression_is_valid(*expr)
                && matches!(
                    typed.expression_table.expression(*expr),
                    ExpressionNode::Integer(_) | ExpressionNode::Boolean(_)
                )
        }
        TypeReferenceNode::Named { symbol, .. } => {
            symbol.is_valid()
                && (typed.data_type_parameter_by_symbol(*symbol).is_some()
                    || !matches!(
                        typed.symbols.get(*symbol).kind,
                        symbols::SymbolKind::Const
                            | symbols::SymbolKind::Parameter
                            | symbols::SymbolKind::Local
                    ))
        }
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Generic { .. } => true,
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
pub(super) fn checked_source_application(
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
    use crate::source_state::static_operand_binding::Stop;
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
        return Err(refuse_at(
            machine,
            Unserved::Type("record application with unresolved type binders"),
        ));
    }
    let selected = typed
        .data_application_definition(semantic)
        .or_else(|| typed.closed_data_definition(semantic))
        .ok_or_else(|| {
            malformed(
                machine,
                "record application without its exact retained declaration",
            )
        })?;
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
        if template.quotient.is_some() || data.quotient.is_some() {
            return Err(refuse_at(
                machine,
                Unserved::Type("record application with unlowered quotient premises"),
            ));
        }
        if template.cleanup_selection.is_some() != data.cleanup_selection.is_some() {
            return Err(malformed(
                machine,
                "record application changed its cleanup selection",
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
                        TypeParameterKind::Implementation => {
                            symbols::SymbolKind::ConformanceParameter
                        }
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
            let parameter_origin = || {
                crate::SourceOrigin::of(
                    typed
                        .symbols
                        .symbol_source_span(parameter.symbol)
                        .unwrap_or_default(),
                )
            };
            let map_stop = |stop| match stop {
                Stop::Rejected(reason) => crate::reject(machine, parameter_origin(), reason),
                Stop::Unserved(reason) => crate::read::unavailable(machine, reason),
                Stop::Defect(reason) => malformed(machine, reason),
            };
            let unserved_for_parameter = |what, actual| {
                let mut refusal = refuse_at(machine, Unserved::Type(what));
                refusal.detail.push_str(&format!(
                    " `{}` for parameter `{}` of `{}`",
                    typed.display_type_reference_with_constraints(actual),
                    parameter.name.as_str(),
                    template.name.as_str(),
                ));
                refusal
            };
            if parameter.bounds != crate::source_state::data::DataProperties::default() {
                if parameter.kind != TypeParameterKind::Type {
                    return Err(crate::reject(
                        machine,
                        parameter_origin(),
                        "only a type parameter can carry a property bound",
                    ));
                }
                let supplied = scope
                    .supplied_type_reference(typed, *argument)
                    .map_err(|reason| malformed(machine, reason))?;
                crate::source_state::static_operand_binding::type_argument_meets_bounds(
                    typed,
                    parameter,
                    supplied.reference,
                )
                .map_err(map_stop)?;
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
                                unserved_for_parameter(what, supplied.reference)
                            }
                            SelectedMachine::Rejected(rule) => {
                                crate::reject(machine, parameter_origin(), rule)
                            }
                            SelectedMachine::Malformed(what) => malformed(machine, what),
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
                        check_record_operations(typed, required, &signature_scope(), &supplied)
                            .map_err(map_stop)?;
                        binders.push(parameter.symbol);
                        substitutions.push((parameter.symbol, *argument));
                        continue;
                    }
                    let erased_index = is_erased_value_index(typed, template, parameter);
                    let resolved_type = {
                        let base = typed
                            .type_reference_table
                            .unconstrained_type_reference(type_reference);
                        match typed.type_reference_table.type_reference(base) {
                            TypeReferenceNode::Named { symbol, .. } => parameters
                                .iter()
                                .zip(arguments)
                                .find(|(param, _)| {
                                    param.symbol == *symbol
                                        && matches!(param.kind, TypeParameterKind::Type)
                                })
                                .map(|(_, actual)| *actual)
                                .unwrap_or(type_reference),
                            _ => type_reference,
                        }
                    };
                    let resolved_base = typed
                        .type_reference_table
                        .unconstrained_type_reference(resolved_type);
                    let carrier = match typed.type_reference_table.type_reference(resolved_base) {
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
                                .primitive_type_reference(resolved_type)
                                .ok_or_else(|| {
                                    malformed(
                                        machine,
                                        "record const argument has no integer carrier",
                                    )
                                })?;
                        if !scope.integer_argument_matches(typed, *argument, expected) {
                            if erased_index && is_runtime_value_argument(typed, &scope, *argument) {
                                runtime_value_argument = true;
                            } else if scope.admits_argument(typed, *argument)
                                && is_definitive_integer_carrier_mismatch(typed, &scope, *argument)
                            {
                                return Err(crate::reject(
                                    machine,
                                    parameter_origin(),
                                    "record const argument does not inhabit its declared carrier",
                                ));
                            } else {
                                return Err(refuse_at(
                                    machine,
                                    Unserved::Type(
                                        "record const argument does not inhabit its declared carrier",
                                    ),
                                ));
                            }
                        }
                    } else if erased_index && is_runtime_value_argument(typed, &scope, *argument) {
                        runtime_value_argument = true;
                    } else {
                        if !crate::source_state::canonical_const_carrier_is_supported(
                            typed,
                            resolved_type,
                        ) {
                            return Err(refuse_at(
                                machine,
                                Unserved::Type(
                                    "record const argument with an unsupported canonical carrier",
                                ),
                            ));
                        }
                        let supplied = scope
                            .supplied_type_reference(typed, *argument)
                            .map_err(|reason| malformed(machine, reason))?;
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
                        if let Some(value) = crate::source_state::canonical_const_argument_value(
                            typed,
                            supplied.reference,
                        ) {
                            let boolean = matches!(typed.type_reference_table.type_reference(resolved_base),
                                TypeReferenceNode::Named { symbol, .. } if typed.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::Bool));
                            let matches_carrier = if boolean {
                                value.type_name == "bool" && matches!(value.decode_encoding(), Some(application_identity::const_value::DecodedCanonicalConstValue::Boolean(_)))
                            } else {
                                typed.type_identity_text(expected).as_deref()
                                    == Some(value.type_name.as_str())
                            };
                            if !matches_carrier {
                                return Err(crate::reject(
                                    machine,
                                    parameter_origin(),
                                    "record const argument has another declared carrier",
                                ));
                            }
                        } else if scope.admits_argument(typed, *argument)
                            && let TypeReferenceNode::Named { symbol, .. } = typed
                                .type_reference_table
                                .type_reference(supplied.reference)
                            && let Some(declared) = typed.data_type_parameter_by_symbol(*symbol)
                            && let crate::source_state::data::TypeParameterKind::Const {
                                type_reference: actual_carrier,
                            } = declared.kind
                        {
                            let actual = supplied.scope.type_identity(typed, actual_carrier);
                            if typed.type_identity_text(expected)
                                != typed.type_identity_text(actual)
                            {
                                return Err(crate::reject(
                                    machine,
                                    parameter_origin(),
                                    "record const argument has another declared carrier",
                                ));
                            }
                        } else {
                            return Err(refuse_at(
                                machine,
                                Unserved::Type("record const argument has no canonical value"),
                            ));
                        }
                    }
                }
                TypeParameterKind::Implementation => {
                    let Some(bound) = template
                        .conformance_bounds
                        .iter()
                        .find(|bound| bound.binder == parameter.symbol)
                    else {
                        return Err(malformed(
                            machine,
                            "record application implementation parameter lost its conformance bound",
                        ));
                    };
                    if !bound.arguments.is_empty() || !bound.lifetime_arguments.is_empty() {
                        return Err(refuse_at(
                            machine,
                            Unserved::Type(
                                "record application implementation parameter bounded by an applied trait",
                            ),
                        ));
                    }
                    let supplied = scope
                        .supplied_type_reference(typed, *argument)
                        .map_err(|reason| malformed(machine, reason))?;
                    let TypeReferenceNode::Named { symbol, .. } = typed
                        .type_reference_table
                        .type_reference(supplied.reference)
                    else {
                        if let TypeReferenceNode::Generic { base_symbol, .. } = typed
                            .type_reference_table
                            .type_reference(supplied.reference)
                        {
                            if !typed.symbols.symbols().nodes().is_valid(*base_symbol) {
                                return Err(malformed(
                                    machine,
                                    "record application implementation argument lost its symbol",
                                ));
                            }
                            if typed.symbols.get(*base_symbol).kind
                                == symbols::SymbolKind::Conformance
                            {
                                return Err(refuse_at(
                                    machine,
                                    Unserved::Type(
                                        "record application implementation argument is an applied conformance",
                                    ),
                                ));
                            }
                        }
                        return Err(crate::reject(
                            machine,
                            parameter_origin(),
                            "record implementation argument must name a conformance",
                        ));
                    };
                    let satisfied = symbol.is_valid()
                        && (scope.admits_argument(typed, *argument)
                            || typed
                                .conformance_by_symbol(*symbol)
                                .filter(|conformance| {
                                    conformance.type_parameters.is_empty()
                                        && conformance.lifetime_parameters.is_empty()
                                })
                                .and_then(|conformance| {
                                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                                        typed,
                                        conformance,
                                    )
                                })
                                .and_then(|applied| {
                                    applied.declaring_scope(typed, bound.trait_symbol)
                                })
                                .is_some());
                    if !satisfied {
                        return Err(crate::reject(
                            machine,
                            crate::SourceOrigin::of(
                                typed
                                    .symbols
                                    .symbol_source_span(parameter.symbol)
                                    .unwrap_or_default(),
                            ),
                            "record implementation argument does not satisfy its trait bound",
                        ));
                    }
                    binders.push(parameter.symbol);
                    substitutions.push((parameter.symbol, *argument));
                    continue;
                }
                _ => {
                    return Err(refuse_at(
                        machine,
                        Unserved::Type("record application with unsupported parameter kinds"),
                    ));
                }
            }
            if !runtime_value_argument
                && !crate::source_state::domain::index_argument_is_closed(typed, *argument)
                && !scope.admits_argument(typed, *argument)
            {
                return Err(unserved_for_parameter(
                    "record application with an unresolved argument",
                    *argument,
                ));
            }
            if !runtime_value_argument
                && scope.region_free_type_identity(typed, *argument).is_none()
                && !(borrowed_storage && retained_regions(typed, &scope, *argument).is_some())
            {
                return Err(refuse_at(
                    machine,
                    Unserved::Type("record application whose reference regions are not retained"),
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
    let constructor_matches =
        typed.data_constructor_definition(reference, template.symbol) == Some(selected);
    let is_trait_selected = typed.symbols.get(selected.symbol).kind == symbols::SymbolKind::Trait;
    let mut seen_expected_fields: Vec<(u32, u32)> = Vec::new();
    let mut seen_expected_variants: Vec<(u32, u32)> = Vec::new();
    let mut same_field = |expected: &DataField, actual: &DataField, owner, fast_owner_ok: bool| {
        let key = (expected.symbol.arena_index(), expected.symbol.generation());
        let first_seen = match seen_expected_fields.binary_search(&key) {
            Ok(_) => false,
            Err(index) => {
                seen_expected_fields.insert(index, key);
                true
            }
        };
        let constructor_ok = if fast_owner_ok
            && first_seen
            && constructor_matches
            && !is_trait_selected
            && typed.is_record_field_declaration(expected.symbol)
        {
            let parent = typed.symbols.get(expected.symbol).parent;
            let source_owner = if typed.symbols.get(parent).kind == symbols::SymbolKind::Variant {
                typed.symbols.get(parent).parent
            } else {
                parent
            };
            if source_owner == template.symbol {
                true
            } else {
                typed.data_constructor_field(reference, template.symbol, expected.symbol)
                    == Some(actual)
            }
        } else {
            typed.data_constructor_field(reference, template.symbol, expected.symbol)
                == Some(actual)
        };
        constructor_ok
            && (selected.symbol != template.symbol || expected.symbol == actual.symbol)
            && typed.symbols.symbols().nodes().is_valid(actual.symbol)
            && typed.is_record_field_declaration(actual.symbol)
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
                    !same_field(expected, actual, selected.symbol, true)
                }
                (DataMember::Variant(expected), DataMember::Variant(actual)) => {
                    let expected_fields = typed.data_payload_fields(expected);
                    let actual_fields = typed.data_payload_fields(actual);
                    let variant_key = (expected.symbol.arena_index(), expected.symbol.generation());
                    let first_variant = match seen_expected_variants.binary_search(&variant_key) {
                        Ok(_) => false,
                        Err(index) => {
                            seen_expected_variants.insert(index, variant_key);
                            true
                        }
                    };
                    let case_ok = if first_variant
                        && constructor_matches
                        && expected.symbol.is_valid()
                        && typed.symbols.get(expected.symbol).kind == symbols::SymbolKind::Variant
                        && typed.symbols.get(expected.symbol).parent == template.symbol
                    {
                        true
                    } else {
                        typed.data_constructor_case(reference, template.symbol, expected.symbol)
                            == Some(actual)
                    };
                    let header_matches =
                        expected.identity == actual.identity && expected.name == actual.name;
                    !case_ok
                        || (selected.symbol == template.symbol && expected.symbol != actual.symbol)
                        || !typed.symbols.symbols().nodes().is_valid(actual.symbol)
                        || typed.symbols.get(actual.symbol).kind != symbols::SymbolKind::Variant
                        || typed.symbols.get(actual.symbol).parent != selected.symbol
                        || !header_matches
                        || expected.requires_facts != actual.requires_facts
                        || expected.retired_payload_identities != actual.retired_payload_identities
                        || expected_fields.len() != actual_fields.len()
                        || expected_fields
                            .iter()
                            .zip(actual_fields)
                            .any(|(expected, field)| {
                                !same_field(expected, field, actual.symbol, header_matches)
                            })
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

pub(super) fn same_substitutions(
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
                        TypeParameterKind::Implementation => {
                            let named =
                                |scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
                                 argument: &TypeReferenceHandle| {
                                    let supplied =
                                        scope.supplied_type_reference(typed, *argument).ok()?;
                                    let TypeReferenceNode::Named { symbol, .. } = typed
                                        .type_reference_table
                                        .type_reference(supplied.reference)
                                    else {
                                        return None;
                                    };
                                    symbol.is_valid().then_some(*symbol)
                                };
                            let left = named(&left.scope, left_argument);
                            left.is_some() && left == named(&right.scope, right_argument)
                        }
                        _ => false,
                    }
                },
            )
}
