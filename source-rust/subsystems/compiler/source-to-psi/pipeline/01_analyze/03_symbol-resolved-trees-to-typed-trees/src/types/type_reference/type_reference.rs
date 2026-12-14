/*
Written type-reference lowering (`type_reference`), domain alias expansion,
domain constraint normalization, closed const-argument applications, and
generic origin validation.
*/

pub(crate) mod alias_uses;
pub(crate) mod arithmetic_results;
pub(crate) mod carrier_qualifications;
pub(crate) mod computed_results;
pub(crate) mod const_arguments;
pub(crate) mod constraints;
pub(crate) mod direct;
pub(crate) mod domain_aliases;
pub(crate) mod domain_constraints;
#[cfg(test)]
mod domain_exposure_tests;
pub(crate) mod generic_origins;
pub(crate) mod table;

use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolHandle;
use symbols::SymbolKind;

pub(crate) fn retain_supplied_operand_owner(
    source_trees: &resolved::SymbolResolvedTrees,
    typed_trees: &mut typed::TypedTrees,
    reference: typed::types::TypeReferenceHandle,
    owner: resolved::types::OperandLifetimeOwnerHandle,
    lexical_owner: SymbolHandle,
) -> Result<(), Diagnostic> {
    if lexical_owner.is_valid() {
        typed_trees
            .type_reference_table
            .retain_operand_lifetime_owner(reference, lexical_owner)
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            })?;
    }
    if !owner.is_valid() {
        return Ok(());
    }
    let declaration = source_trees
        .tables
        .types
        .operand_lifetime_owners
        .get(owner)
        .declaration;
    if !declaration.is_valid() {
        return Err(
            Diagnostic::error("supplied operand has no resolved lifetime owner")
                .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument),
        );
    }
    typed_trees
        .type_reference_table
        .retain_operand_lifetime_owner(reference, declaration)
        .map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })
}

pub(crate) use arithmetic_results::retain_arithmetic_result_type;
pub(crate) use computed_results::retain_computed_result_types;
pub(crate) use const_arguments::{
    canonical_domain_indices, normalize_const_argument_carriers_in_cohort,
    selected_domain_application,
};
pub(crate) use generic_origins::validate_computed_arguments;

use direct::lower_type_reference_handle_with_context;
use table::lower_type_reference_handle_from_table_with_context;

/// Controls whether naming a closed trait synthesizes its runtime
/// operation-record `DataDefinition`. Static `const` parameter schemas admit
/// open callable contracts (`wiki/spec/language/generics.md#callable-parameter-types`)
/// and must not force runtime materialization unless the trait is actually used
/// in a runtime value position.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OperationRecordRetention {
    Retain,
    StaticSchema,
}

pub(crate) fn lower_type_reference_into_table(
    lowerer: &mut Lowerer,
    type_reference: &resolved::types::TypeReference,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_declared_operand_with_retention(
        lowerer.source_trees,
        Some(&lowerer.generic_origins),
        &mut lowerer.typed_trees,
        lowerer.source_owner,
        lowerer.type_reference_exposure,
        type_reference,
        None,
        OperationRecordRetention::Retain,
    )
}

pub(crate) fn lower_static_parameter_type_reference_into_table(
    lowerer: &mut Lowerer,
    type_reference: &resolved::types::TypeReference,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    // A const binder needs a type before specialization. Diagnose the
    // written name here, before typed identifiers lose their spans.
    if let Some(name) =
        super::undeclared_type_names::unresolved_name(lowerer.source_trees, type_reference, true)
        && name.is_source_backed()
        && !crate::source_symbols::is_builtin_type_spelling(name.as_str())
    {
        return Err(Diagnostic::error(format!(
            "cannot resolve `{name}` as the type of a const parameter"
        ))
        .with_refusal_kind(TypingRefusalKind::InvalidConstArgument)
        .with_source_span(name.source_span()));
    }
    lower_declared_operand_with_retention(
        lowerer.source_trees,
        Some(&lowerer.generic_origins),
        &mut lowerer.typed_trees,
        lowerer.source_owner,
        lowerer.type_reference_exposure,
        type_reference,
        None,
        OperationRecordRetention::StaticSchema,
    )
}

fn trait_parameters(
    source: &resolved::SymbolResolvedTrees,
    declaration: SymbolHandle,
) -> &[resolved::data::TypeParameter] {
    if !declaration.is_valid()
        || !source.symbols.symbols().nodes().is_valid(declaration)
        || source.symbols.get(declaration).kind != SymbolKind::Trait
    {
        return &[];
    }
    source
        .trait_definition(declaration)
        .map(|definition| source.trait_type_parameters(definition))
        .unwrap_or_default()
}

/// Lower each written operand in the role its receiving trait declares.
/// The surrounding declaration owns every type created for its application.
pub(crate) fn lower_trait_arguments(
    lowerer: &mut Lowerer,
    declaration: SymbolHandle,
    arguments: arena::HandleSpan<resolved::types::TypeReference>,
) -> Result<Vec<typed::types::TypeReferenceHandle>, Diagnostic> {
    let first = lowerer
        .typed_trees
        .type_reference_table
        .type_reference_count();
    let lowered = direct::lower_application_arguments(
        lowerer.source_trees,
        Some(&lowerer.generic_origins),
        &mut lowerer.typed_trees,
        declaration,
        lowerer.source_trees.child_type_references(arguments),
        lowerer.type_reference_exposure,
    )?;
    retain_new_type_owners(&mut lowerer.typed_trees, lowerer.source_owner, first)?;
    Ok(lowered)
}

pub(crate) fn lower_declared_operand(
    source: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    owner: symbols::SymbolHandle,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    reference: &resolved::types::TypeReference,
    parameter: Option<&resolved::data::TypeParameter>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_declared_operand_with_retention(
        source,
        None,
        target,
        owner,
        exposure,
        reference,
        parameter,
        OperationRecordRetention::Retain,
    )
}

#[allow(clippy::too_many_arguments)]
fn lower_declared_operand_with_retention(
    source: &resolved::SymbolResolvedTrees,
    origins: Option<&generic_origins::GenericOriginIndex>,
    target: &mut typed::TypedTrees,
    owner: symbols::SymbolHandle,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    reference: &resolved::types::TypeReference,
    parameter: Option<&resolved::data::TypeParameter>,
    retention: OperationRecordRetention,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    let first = target.type_reference_table.type_reference_count();
    let reference = direct::lower_operand_with_retention(
        source, origins, target, reference, exposure, parameter, retention,
    )?;
    retain_new_type_owners(target, owner, first)?;
    Ok(reference)
}

/// A declared type keeps its lexical owner when another reader later uses it.
/// Supplied arguments already retain their own owners and must keep them.
pub(crate) fn retain_new_type_owners(
    target: &mut typed::TypedTrees,
    owner: symbols::SymbolHandle,
    first: usize,
) -> Result<(), Diagnostic> {
    if !owner.is_valid() {
        return Ok(());
    }
    if first >= target.type_reference_table.type_reference_count() {
        return Ok(());
    }
    let mut inline = [typed::types::TypeReferenceHandle::invalid(); 8];
    let mut inline_len = 0usize;
    let mut overflow = Vec::new();
    for (reference, _) in target.type_reference_table.type_reference_rows_from(first) {
        if inline_len < inline.len() {
            inline[inline_len] = reference;
            inline_len += 1;
        } else {
            overflow.push(reference);
        }
    }
    for reference in inline[..inline_len].iter().chain(overflow.iter()) {
        target
            .type_reference_table
            .retain_operand_lifetime_owner(*reference, owner)
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            })?;
    }
    Ok(())
}

pub(crate) fn lower_return_type(
    lowerer: &mut Lowerer,
    written: &Option<resolved::types::TypeReference>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    match written {
        Some(type_reference) => lower_type_reference_into_table(lowerer, type_reference),
        None => Ok(typed::types::TypeReferenceHandle::invalid()),
    }
}

pub(crate) fn lower_type_reference_into_trees_with_exposure(
    source_trees: &resolved::SymbolResolvedTrees,
    typed_trees: &mut typed::TypedTrees,
    type_reference: &resolved::types::TypeReference,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_type_reference_into_trees_with_origins(
        source_trees,
        None,
        typed_trees,
        type_reference,
        exposure,
    )
}

pub(crate) fn lower_type_reference_into_trees_with_origins(
    source_trees: &resolved::SymbolResolvedTrees,
    origins: Option<&generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    type_reference: &resolved::types::TypeReference,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_type_reference_handle_with_context(
        source_trees,
        origins,
        typed_trees,
        type_reference,
        exposure.into(),
    )
}

pub(crate) fn lower_type_reference_handle_from_table(
    lowerer: &mut Lowerer,
    type_reference: resolved::types::TypeReferenceHandle,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    let first = lowerer
        .typed_trees
        .type_reference_table
        .type_reference_count();
    let reference = lower_type_reference_handle_from_table_with_context(
        lowerer.source_trees,
        Some(&lowerer.generic_origins),
        &mut lowerer.typed_trees,
        type_reference,
        Some(AuthoredDeclarationSelectionExposure::PrivateImplementation),
    )?;
    retain_new_type_owners(&mut lowerer.typed_trees, lowerer.source_owner, first)?;
    Ok(reference)
}

pub(crate) fn retain_type_reference_recipe_selection(
    source: &resolved::SymbolResolvedTrees,
    typed: &mut typed::TypedTrees,
    name: &resolved::name::DiagnosticName,
    symbol: SymbolHandle,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    kind: AuthoredDeclarationSelectionKind,
) -> Result<Option<AuthoredDeclarationSelectionOccurrenceId>, Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
    use crate::source_selections::AuthoredDeclarationSelectionCoordinateError as CoordinateError;
    let Some(exposure) = exposure else {
        return Ok(None);
    };
    if !name.is_source_backed() {
        return Ok(None);
    }
    if symbol.is_valid()
        && (source.symbols.builtin_type_atom(symbol).is_some()
            || matches!(
                source.symbols.get(symbol).kind,
                SymbolKind::Parameter
                    | SymbolKind::TypeParameter
                    | SymbolKind::MachineParameter
                    | SymbolKind::ConformanceParameter
                    | SymbolKind::PropositionParameter
                    | SymbolKind::PropositionMachineParameter
                    | SymbolKind::Local
            ))
    {
        return Ok(None);
    }
    if symbol.is_valid() {
        retain_type_reference_selection(source, typed, name, symbol, Some(exposure), kind)?;
    }
    match typed
        .authored_declaration_selections()
        .source_coordinate_occurrence(name.source_span(), exposure, kind)
    {
        Ok(occurrence) => Ok(Some(occurrence)),
        Err(CoordinateError::Missing) if !symbol.is_valid() => typed
            .record_late_bound_authored_declaration_selection(
                name.source_span(),
                exposure,
                kind,
                Binding::CheckedStaticPathSegment,
            )
            .map(Some)
            .map_err(|reason| {
                Diagnostic::error(format!(
                    "failed to retain original static type recipe selection: {reason:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::AuthoredSelectionCustodyInvalid)
                .with_source_span(name.source_span())
            }),
        Err(reason) => Err(Diagnostic::error(format!(
            "original static type recipe selection has no unique source custody: {reason}"
        ))
        .with_refusal_kind(TypingRefusalKind::AuthoredSelectionCustodyInvalid)
        .with_source_span(name.source_span())),
    }
}

pub(crate) fn retain_type_reference_selection(
    source_trees: &resolved::SymbolResolvedTrees,
    typed_trees: &mut typed::TypedTrees,
    name: &resolved::name::DiagnosticName,
    symbol: SymbolHandle,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
    kind: AuthoredDeclarationSelectionKind,
) -> Result<(), Diagnostic> {
    retain_type_reference_selection_with_origins(
        source_trees,
        None,
        typed_trees,
        name,
        symbol,
        exposure,
        kind,
    )
}

pub(crate) fn retain_type_reference_selection_with_origins(
    source_trees: &resolved::SymbolResolvedTrees,
    origins: Option<&generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    name: &resolved::name::DiagnosticName,
    symbol: SymbolHandle,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
    kind: AuthoredDeclarationSelectionKind,
) -> Result<(), Diagnostic> {
    let Some(exposure) = exposure.into() else {
        return Ok(());
    };
    if !name.is_source_backed()
        || !symbol.is_valid()
        || source_trees.symbols.builtin_type_atom(symbol).is_some()
    {
        return Ok(());
    }
    if let Some(application) = generic_origins::application(source_trees, origins, name, symbol)? {
        lower_type_reference_handle_with_context(
            source_trees,
            origins,
            typed_trees,
            application,
            Some(exposure),
        )?;
        return Ok(());
    }
    if matches!(
        source_trees.symbols.get(symbol).kind,
        SymbolKind::Parameter
            | SymbolKind::TypeParameter
            | SymbolKind::MachineParameter
            | SymbolKind::ConformanceParameter
            | SymbolKind::PropositionParameter
            | SymbolKind::PropositionMachineParameter
            | SymbolKind::Local
    ) {
        return Ok(());
    }
    typed_trees
        .record_resolved_authored_declaration_selection_once(
            name.source_span(),
            exposure,
            kind,
            symbol,
        )
        .map(|_| ())
        .map_err(|error| {
            Diagnostic::error(format!(
                "failed to retain authored type-reference selection: {error:?}"
            ))
            .with_refusal_kind(TypingRefusalKind::AuthoredSelectionCustodyInvalid)
            .with_source_span(name.source_span())
        })
}

/// A closed trait used as a value has one ordinary field per unique originating
/// named requirement across its direct and inherited traits (`conformances.md`,
/// "Construction and inherited fields"). Diamond inheritance contributes one
/// field per originating declaration; distinct origins remain distinct fields
/// even when their short names coincide. Retain each requirement's own symbol
/// and callable type so projections cannot substitute a different route with
/// the same signature.
pub(super) fn retain_operation_record(
    source: &resolved::SymbolResolvedTrees,
    typed: &mut typed::TypedTrees,
    symbol: SymbolHandle,
) {
    if !source.symbols.symbols().nodes().is_valid(symbol)
        || source.symbols.get(symbol).kind != symbols::SymbolKind::Trait
        || typed.data_definition_by_symbol(symbol).is_some()
    {
        return;
    }
    let Some(owner) = source.roots.trait_definition(symbol) else {
        return;
    };
    let mut visited = Vec::new();
    let mut operations = Vec::new();
    let mut declared_fields = Vec::new();
    if !collect_closed_operation_record_requirements(
        source,
        symbol,
        true,
        &mut visited,
        &mut operations,
        &mut declared_fields,
    ) || (operations.is_empty() && declared_fields.is_empty())
    {
        return;
    }
    let mut lowered_trait_fields: Vec<(SymbolHandle, typed::data::DataField)> =
        Vec::with_capacity(declared_fields.len());
    for (declaring_trait, field_symbol) in &declared_fields {
        let Some(declaring_def) = typed.trait_definition_by_symbol(*declaring_trait) else {
            return;
        };
        let Some(field) = typed
            .trait_fields(declaring_def)
            .iter()
            .find(|field| field.symbol == *field_symbol)
            .cloned()
        else {
            return;
        };
        lowered_trait_fields.push((*declaring_trait, field));
    }
    let (type_parameters, predicate_subject_symbol, requires_facts) =
        if let Some(lowered_trait) = typed.trait_definition_by_symbol(symbol) {
            (
                if owner.type_parameters.is_empty() {
                    arena::HandleSpan::empty()
                } else {
                    lowered_trait.type_parameters
                },
                lowered_trait.predicate_subject_symbol,
                lowered_trait.requires_facts,
            )
        } else {
            if !owner.type_parameters.is_empty() || !owner.requires_facts.is_empty() {
                return;
            }
            (
                arena::HandleSpan::empty(),
                SymbolHandle::invalid(),
                arena::HandleSpan::empty(),
            )
        };
    let mut record = typed::data::DataDefinition {
        symbol,
        name: crate::lowerer::name::lower_name(&owner.name),
        is_public: owner.is_public,
        properties: typed::data::DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        },
        type_parameters,
        predicate_subject_symbol,
        requires_facts,
        ..Default::default()
    };
    let refinement_clauses: Vec<typed::trait_definition::TraitRefinementClause> =
        if owner.refines.is_some() {
            let Some(lowered_trait) = typed.trait_definition_by_symbol(symbol) else {
                return;
            };
            lowered_trait.refinement_clauses.clone()
        } else {
            Vec::new()
        };
    for (operation_index, (declaring_trait, operation)) in operations.iter().enumerate() {
        let matching_clauses: Vec<&typed::trait_definition::TraitRefinementClause> =
            if refinement_clauses.is_empty() {
                Vec::new()
            } else {
                refinement_clauses
                    .iter()
                    .filter(|clause| {
                        clause.requirement.is_none()
                            || clause
                                .requirement
                                .as_ref()
                                .is_some_and(|name| name.as_str() == operation.name.as_str())
                    })
                    .collect()
            };
        let contract = if !matching_clauses.is_empty()
            && let Some((_, base_signature)) = typed.trait_machine_signature(operation.symbol)
        {
            let mut refined = base_signature.clone();
            for clause in matching_clauses {
                if let typed::trait_definition::TraitRefinementReach::Concrete(row) =
                    clause.service_reach
                {
                    refined.service_reach_row = row;
                    refined.contract_axes.reaches = language_core::ReachAxis::Closed;
                }
                clause.apply_operational_bounds(&mut refined);
            }
            typed.tables.runtime_callable_contracts.insert(
                typed::callable_values::RuntimeCallableContract {
                    signature: refined,
                    lexical_owner: symbol,
                    resolved_source: None,
                },
            )
        } else {
            let tables = &mut typed.tables;
            tables.runtime_callable_lowering.requirement(
                &mut tables.runtime_callable_contracts,
                operation.symbol,
                *declaring_trait,
            )
        };
        let type_reference = typed
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Callable { contract });
        let short_name_collides = operations
            .iter()
            .enumerate()
            .any(|(other_index, (_, other))| {
                other_index != operation_index && other.name.as_str() == operation.name.as_str()
            });
        let field_name = if short_name_collides {
            typed::name::Identifier::generated(format!(
                "{}::{}",
                source.symbols.display_path(*declaring_trait, "::"),
                operation.name.as_str()
            ))
        } else {
            crate::lowerer::name::lower_name(&operation.name)
        };
        typed.push_data_member(
            &mut record,
            typed::data::DataMember::Field(typed::data::DataField {
                symbol: operation.symbol,
                name: field_name,
                type_reference,
                ..Default::default()
            }),
        );
    }
    for (declaring_trait, mut field) in lowered_trait_fields {
        let short_name_collides = operations
            .iter()
            .any(|(_, other)| other.name.as_str() == field.name.as_str())
            || declared_fields.iter().any(|(_, other_sym)| {
                *other_sym != field.symbol && source.symbols.name(*other_sym) == field.name.as_str()
            });
        if short_name_collides {
            field.name = typed::name::Identifier::generated(format!(
                "{}::{}",
                source.symbols.display_path(declaring_trait, "::"),
                field.name.as_str()
            ));
        }
        typed.push_data_member(&mut record, typed::data::DataMember::Field(field));
    }
    typed.push_data_definition(record);
}

/// Core `Provider<R>` requires `R` to name a closed, runtime-materializable
/// requirement trait (or an uninstantiated type parameter inside a generic
/// declaration). Reject concrete non-trait types and non-materializable traits.
pub(super) fn validate_owned_provider_argument(
    source_trees: &resolved::SymbolResolvedTrees,
    typed_trees: &typed::TypedTrees,
    base_symbol: SymbolHandle,
    base_span: source_text::SourceSpan,
    arguments: &[typed::types::TypeReferenceHandle],
) -> Result<(), Diagnostic> {
    if source_trees.symbols.sealed_intrinsic(base_symbol)
        != Some(language_core::sealed_intrinsics::SealedIntrinsic::OwnedProviderData)
    {
        return Ok(());
    }
    let [requirement] = arguments else {
        return Ok(());
    };
    let valid = match typed_trees
        .type_reference_table
        .type_reference(*requirement)
    {
        typed::types::TypeReferenceNode::Named { symbol, .. }
        | typed::types::TypeReferenceNode::Generic {
            base_symbol: symbol,
            ..
        } if source_trees.symbols.symbols().nodes().is_valid(*symbol) => {
            match source_trees.symbols.get(*symbol).kind {
                symbols::SymbolKind::TypeParameter => true,
                symbols::SymbolKind::Trait => {
                    typed_trees.data_definition_by_symbol(*symbol).is_some()
                }
                _ => false,
            }
        }
        _ => false,
    };
    if !valid {
        return Err(Diagnostic::error(
            "Provider<R> requires a closed, runtime-materializable requirement trait",
        )
        .with_refusal_kind(TypingRefusalKind::RuntimeCallableInvalid)
        .with_source_span(base_span));
    }
    Ok(())
}

fn collect_closed_operation_record_requirements<'source>(
    source: &'source resolved::SymbolResolvedTrees,
    trait_symbol: SymbolHandle,
    allow_const_index_parameters: bool,
    visited: &mut Vec<SymbolHandle>,
    out: &mut Vec<(SymbolHandle, &'source resolved::signature::StateSignature)>,
    out_fields: &mut Vec<(SymbolHandle, SymbolHandle)>,
) -> bool {
    if !trait_symbol.is_valid() || !source.symbols.symbols().nodes().is_valid(trait_symbol) {
        return false;
    }
    if visited.contains(&trait_symbol) {
        return true;
    }
    visited.push(trait_symbol);
    let Some(owner) = source.roots.trait_definition(trait_symbol) else {
        return false;
    };
    let allowed_parameters = owner.type_parameters.is_empty()
        || (allow_const_index_parameters
            && source.trait_type_parameters(owner).iter().all(|parameter| {
                matches!(
                    parameter.kind,
                    resolved::data::TypeParameterKind::Const { .. }
                        | resolved::data::TypeParameterKind::Value { .. }
                )
            }));
    if !owner.lifetime_parameters.is_empty()
        || !allowed_parameters
        || !owner.conformance_bounds.is_empty()
    {
        return false;
    }
    if let Some(base) = &owner.refines
        && (!base.symbol.is_valid()
            || !base.lifetime_arguments.is_empty()
            || !base.arguments.is_empty()
            || !collect_closed_operation_record_requirements(
                source,
                base.symbol,
                false,
                visited,
                out,
                out_fields,
            ))
    {
        return false;
    }
    for operation in source.trait_machine_signatures(owner.machines) {
        if !operation.symbol.is_valid()
            || source.symbols.get(operation.symbol).parent != trait_symbol
            || !operation.lifetime_parameters.is_empty()
            || !operation.type_parameters.is_empty()
            || !operation.conformance_bounds.is_empty()
        {
            return false;
        }
        if !out
            .iter()
            .any(|(_, existing)| existing.symbol == operation.symbol)
        {
            out.push((trait_symbol, operation));
        }
    }
    for field in source.trait_fields(owner.fields) {
        if !field.symbol.is_valid() || source.symbols.get(field.symbol).parent != trait_symbol {
            return false;
        }
        if !out_fields
            .iter()
            .any(|(_, existing)| *existing == field.symbol)
        {
            out_fields.push((trait_symbol, field.symbol));
        }
    }
    for requirement in source
        .tables
        .declarations
        .trait_requirements
        .span_or_empty(owner.requires)
    {
        if !requirement.symbol.is_valid()
            || !requirement.lifetime_arguments.is_empty()
            || !requirement.arguments.is_empty()
            || !collect_closed_operation_record_requirements(
                source,
                requirement.symbol,
                false,
                visited,
                out,
                out_fields,
            )
        {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_named_type_reference(
    source_trees: &resolved::SymbolResolvedTrees,
    origins: Option<&generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    symbol: SymbolHandle,
    name: &resolved::name::DiagnosticName,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    parameter: Option<&resolved::data::TypeParameter>,
    retention: OperationRecordRetention,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    /*
        A builtin type spelling in type position names only a builtin type
        (`wiki/spec/language/modules.md#builtin-type-names`), and Psi 02 binds
        every valid one. One left unbound is a family spelling that is not a
        type, such as `u0`; a same-spelled value never stands in for it.
    */
    if !symbol.is_valid() && crate::source_symbols::is_builtin_type_spelling(name.as_str()) {
        return Err(Diagnostic::error(format!(
            "`{name}` is spelled like a builtin type but is not one: an integer width is a positive `u64`, and a value named `{name}` is never read as a type"
        ))
        .with_refusal_kind(TypingRefusalKind::InvalidBuiltinTypeSpelling)
        .with_source_span(name.source_span()));
    }
    retain_type_reference_selection_with_origins(
        source_trees,
        origins,
        typed_trees,
        name,
        symbol,
        exposure,
        AuthoredDeclarationSelectionKind::TypeReference,
    )?;
    // A machine-identity argument selects the declaration itself. In a type
    // position the same requirement supplies a runtime callable contract.
    let names_declaration = parameter.is_some_and(|parameter| match &parameter.kind {
        resolved::data::TypeParameterKind::Machine {
            contract: resolved::data::MachineParameterContract::RequirementIdentity,
        } => true,
        resolved::data::TypeParameterKind::Const { type_reference } => {
            let (param_symbol, param_name) = match type_reference {
                resolved::types::TypeReference::Named { symbol, name, .. } => {
                    (*symbol, name.as_str())
                }
                resolved::types::TypeReference::Generic(application) => {
                    (application.base_symbol, application.base_name.as_str())
                }
                _ => return false,
            };
            if param_symbol.is_valid() {
                source_trees.symbols.core_vocabulary(param_symbol)
                    == Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
                        language_core::core_vocabulary::ReflectionDeclaration::CallableInfo,
                    ))
            } else {
                param_name == "|reflect|::CallableInfo"
            }
        }
        _ => false,
    });
    if !names_declaration
        && source_trees.symbols.symbols().nodes().is_valid(symbol)
        && source_trees.symbols.get(symbol).kind == symbols::SymbolKind::State
        && let owner = source_trees.symbols.get(symbol).parent
        && source_trees.symbols.symbols().nodes().is_valid(owner)
        && source_trees.symbols.get(owner).kind == symbols::SymbolKind::Trait
    {
        let tables = &mut typed_trees.tables;
        let contract = tables.runtime_callable_lowering.requirement(
            &mut tables.runtime_callable_contracts,
            symbol,
            owner,
        );
        return Ok(typed_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Callable { contract }));
    }
    let reference =
        typed_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Named {
                symbol,
                name: crate::lowerer::name::lower_name(name),
            });
    if retention == OperationRecordRetention::Retain {
        retain_operation_record(source_trees, typed_trees, symbol);
    }
    if symbol.is_valid()
        && source_trees.symbols.symbols().nodes().is_valid(symbol)
        && source_trees.symbols.get(symbol).kind == SymbolKind::Const
        && source_trees.const_declaration(symbol).is_some()
    {
        typed_trees
            .type_reference_table
            .attach_constant_origins(
                reference,
                [typed::types::TypeConstantOrigin {
                    declaration: symbol,
                    reference: name.source_span(),
                }],
            )
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            })?;
    }
    Ok(reference)
}

pub(crate) fn retain_static_path_selection(
    typed_trees: &mut typed::TypedTrees,
    path: &[resolved::name::DiagnosticName],
    symbol: SymbolHandle,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
    context: &str,
) -> Result<(), Diagnostic> {
    retain_path_selection(
        typed_trees,
        path,
        symbol,
        exposure,
        AuthoredDeclarationSelectionKind::StaticPathSegment,
        context,
    )
}

pub(crate) fn retain_path_selection(
    typed_trees: &mut typed::TypedTrees,
    path: &[resolved::name::DiagnosticName],
    symbol: SymbolHandle,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
    kind: AuthoredDeclarationSelectionKind,
    context: &str,
) -> Result<(), Diagnostic> {
    retain_path_selection_occurrence(typed_trees, path, symbol, exposure, kind, context).map(|_| ())
}

pub(crate) fn retain_path_selection_occurrence(
    typed_trees: &mut typed::TypedTrees,
    path: &[resolved::name::DiagnosticName],
    symbol: SymbolHandle,
    exposure: impl Into<Option<AuthoredDeclarationSelectionExposure>>,
    kind: AuthoredDeclarationSelectionKind,
    context: &str,
) -> Result<Option<AuthoredDeclarationSelectionOccurrenceId>, Diagnostic> {
    let Some(exposure) = exposure.into() else {
        return Ok(None);
    };
    if !symbol.is_valid() {
        return Ok(None);
    }
    let Some(first) = path.iter().find(|member| member.is_source_backed()) else {
        return Ok(None);
    };
    let last = path
        .iter()
        .rev()
        .find(|member| member.is_source_backed())
        .unwrap_or(first);
    if first.source_span().source_id != last.source_span().source_id {
        return Err(Diagnostic::error(format!(
            "authored {context} path spans more than one source file"
        ))
        .with_refusal_kind(TypingRefusalKind::AuthoredSelectionCustodyInvalid)
        .with_source_span(first.source_span()));
    }
    let source_span = source_text::SourceSpan::new(
        first.source_span().source_id,
        source_text::Span::new(first.source_span().span.start, last.source_span().span.end),
    );
    typed_trees
        .record_resolved_authored_declaration_selection_once(source_span, exposure, kind, symbol)
        .map(Some)
        .map_err(|error| {
            Diagnostic::error(format!(
                "failed to retain authored {context} selection: {error:?}"
            ))
            .with_refusal_kind(TypingRefusalKind::AuthoredSelectionCustodyInvalid)
            .with_source_span(source_span)
        })
}
