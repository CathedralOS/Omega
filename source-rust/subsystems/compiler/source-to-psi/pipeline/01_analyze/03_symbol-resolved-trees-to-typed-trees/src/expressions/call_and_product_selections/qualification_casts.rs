use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding;
use crate::declaration_selection::AuthoredDeclarationSelectionTarget;
use crate::expressions::operand_owners::CohortOperandOwners;
use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::types::{
    DomainConstraint, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use crate::tables::expression_table;
use crate::types::type_reference::domain_constraints::normalize_domain_constraints_for_type;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub(crate) fn normalize_qualification_casts_in_cohort(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut CohortOperandOwners,
    cast_destinations: &super::construction_destinations::CastDestinations,
) -> Result<(), Diagnostic> {
    let expression_frontier = cohort.typed_expressions;
    let sites = expression_table(program)
        .iter_expressions_from(expression_frontier + 1)
        .filter_map(|(handle, expression)| {
            let ExpressionNode::Cast(_) = expression else {
                return None;
            };
            Some(handle)
        })
        .collect::<Vec<_>>();
    // A value cast's declared target supplies its result type before an
    // enclosing operator or domain-entry run reads that operand. Checking
    // the conversion itself still belongs to the lowered-form checker.
    for handle in &sites {
        let cast = *program.expression_table.cast_node(*handle).unwrap();
        if !cast.semantic_domain.is_empty() || cast.form.entry().is_some() {
            continue;
        }
        if cast.form == language_core::CastForm::Value && cast.target_type.is_valid() {
            reject_retired_domain_type_cast(source, program, *handle, cast.target_type)?;
        }
        let result = if cast.domain == numerics::arithmetic::ArithmeticDomain::Exact {
            Some(cast.target_type)
        } else if let TypeReferenceNode::Named { symbol, .. } = program
            .type_reference_table
            .type_reference(cast.target_type)
        {
            program
                .type_reference_table
                .find_arithmetic_result_type_reference(*symbol, cast.domain)
        } else {
            program
                .type_reference_table
                .find_policy_qualified_type_reference(cast.target_type, cast.domain)
        };
        let result = result.unwrap_or_default();
        if let ExpressionNode::Cast(target) = program.expression_table.expression_mut(*handle) {
            target.result_type = result;
        }
        if result.is_valid() {
            owners.propagate_expression(program, *handle);
        }
    }
    crate::expressions::expression_meanings::prepare_in_cohort(
        source,
        program,
        cohort,
        owners,
        cast_destinations,
    )?;
    if sites.is_empty() {
        owners.sync_applications(program);
        return Ok(());
    }
    let mut updates = Vec::new();
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut mutated_casts = Vec::new();
    let mut owners_ensured = false;

    for handle in sites {
        let cast = *program.expression_table.cast_node(handle).unwrap();
        if cast.form == language_core::CastForm::Value && cast.semantic_domain.is_empty() {
            if !owners_ensured {
                owners.ensure(program, cohort);
                owners_ensured = true;
            }
            let mut carriers = owners
                .expression_owners(handle)
                .map(|owner| types.get(program, owner, cast.value));
            if let Some(Some(carrier)) = carriers.next()
                && carriers.all(|other| other == Some(carrier))
                && let ExpressionNode::Cast(row) = program.expression_table.expression_mut(handle)
            {
                row.operand_type = carrier;
                mutated_casts.push(handle);
            }
        }
        // A run typing deferred to its declaration has no types to settle.
        if cast.form.entry().is_some() && !cast.result_type.is_valid() {
            continue;
        }
        // Policy entries were accounted together; ordinary value casts
        // already retain the result of their declared target above.
        if cast.semantic_domain.is_empty() {
            continue;
        }
        let authored_occurrence = {
            let mut matching_occurrences = expression_table(program)
                .authored_selection_occurrences(handle)
                .filter(|occurrence| {
                    program
                        .authored_declaration_selections()
                        .get(*occurrence)
                        .is_some_and(|selection| {
                            selection.kind() == AuthoredDeclarationSelectionKind::DomainMembership
                        })
                });
            match (matching_occurrences.next(), matching_occurrences.next()) {
                (Some(occurrence), None) => occurrence,
                (None, _) => {
                    return Err(Diagnostic::error(
                        "internal compiler error: qualification cast recorded 0 domain selections; expected 1",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid));
                }
                (Some(_), Some(_)) => {
                    let total = 2 + matching_occurrences.count();
                    return Err(Diagnostic::error(format!(
                        "internal compiler error: qualification cast recorded {total} domain selections; expected 1",
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid));
                }
            }
        };
        let Some(authored_selection) = program
            .authored_declaration_selections()
            .get(authored_occurrence)
        else {
            return Err(Diagnostic::error(
                "internal compiler error: qualification cast references an unknown domain selection",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid));
        };
        if authored_selection.source_span().span.start >= authored_selection.source_span().span.end
            || !matches!(
                authored_selection.target(),
                AuthoredDeclarationSelectionTarget::LateBound(
                    AuthoredDeclarationSelectionLateBinding::CheckedDomainMembership
                ) | AuthoredDeclarationSelectionTarget::Resolved(_)
            )
        {
            return Err(
                Diagnostic::error(
                    "semantic qualification cast authored domain custody is empty or has the wrong binding family",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
                .with_source_span(authored_selection.source_span()),
            );
        }
        if cast.form.entry().is_some() {
            // Accounting selected this entry against both sides of the cast.
            // In particular, its result can have removed the domain's carrier
            // qualifications. Finalize the original selection at its source.
            updates.push((
                handle,
                authored_occurrence,
                cast.semantic_domain_symbol,
                cast.semantic_domain_id,
            ));
            continue;
        }
        let name = expression_table(program).name_path_string(cast.semantic_domain);
        let arguments = program
            .type_reference_table
            .type_reference_handles(cast.semantic_domain_arguments)
            .to_vec();
        let carrier = cast.target_type;
        let matches = crate::types::type_reference::domain_constraints::select_domain_candidates(
            source,
            program,
            carrier,
            &name,
            Some(authored_selection.source_span()),
            SymbolHandle::invalid(),
            &arguments,
        );
        let [domain] = matches.as_slice() else {
            updates.push((
                handle,
                authored_occurrence,
                SymbolHandle::invalid(),
                semantic_vocabulary::SemanticDomainId::NULL,
            ));
            continue;
        };
        let index_parameters = crate::source_state::domain::index_parameters(program, domain);
        if arguments.len() != index_parameters.len() {
            return Err(Diagnostic::error(format!(
                "domain family `{}` requires {} closed index argument(s), but {} were supplied by `as ... in {name}`",
                domain.name,
                index_parameters.len(),
                arguments.len(),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainIndexArityMismatch));
        }
        let (semantic_id, supplied) = crate::types::type_reference::selected_domain_application(
            program,
            domain.symbol,
            carrier,
            cast.semantic_domain_arguments,
        )?;
        if let ExpressionNode::Cast(selected) = program.expression_table.expression_mut(handle) {
            selected.semantic_domain_arguments = supplied;
        }
        mutated_casts.push(handle);
        updates.push((handle, authored_occurrence, domain.symbol, semantic_id));
    }

    for (_, authored_occurrence, domain, _) in &updates {
        if !domain.is_valid() {
            continue;
        }
        if let Some(resolved) = program
            .authored_declaration_selections()
            .get(*authored_occurrence)
            .and_then(|selection| selection.target().as_resolved().copied())
        {
            if resolved.selected_symbol() != *domain {
                return Err(Diagnostic::error(
                    "internal compiler error: copied qualification cast changed its domain declaration",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid));
            }
            continue;
        }
        program
            .finalize_authored_declaration_selection(
                *authored_occurrence,
                AuthoredDeclarationSelectionLateBinding::CheckedDomainMembership,
                *domain,
            )
            .map_err(|error| {
                Diagnostic::error(format!(
                    "failed to finalize semantic qualification-cast domain custody: {error:?}",
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
            })?;
    }

    for (handle, _, domain, semantic_id) in updates {
        let Some(authored) = program.expression_table.cast_node(handle) else {
            continue;
        };
        let authored = *authored;
        if authored.form.entry().is_some() {
            continue;
        }
        let result_type = if let Some(declaration) = program.domain_definition(domain) {
            let qualification = DomainConstraint {
                name: declaration.name.clone(),
                symbol: domain,
                arguments: program
                    .type_reference_table
                    .type_reference_handles(authored.semantic_domain_arguments)
                    .to_vec(),
                ..DomainConstraint::default()
            };
            let constraints = program
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(qualification)]);
            let result = program
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: authored.target_type,
                    constraints,
                });
            normalize_domain_constraints_for_type(source, program, result)?;
            result
        } else {
            TypeReferenceHandle::invalid()
        };
        let ExpressionNode::Cast(cast) = program.expression_table.expression_mut(handle) else {
            continue;
        };
        cast.semantic_domain_symbol = domain;
        cast.semantic_domain_id = semantic_id;
        cast.result_type = result_type;
        if cast.form.is_recast() && result_type.is_valid() {
            cast.target_type = result_type;
        }
        if result_type.is_valid() {
            mutated_casts.push(handle);
        }
    }
    owners.propagate_expressions(program, mutated_casts);
    owners.sync_applications(program);
    Ok(())
}

/// Diagnose retired whole-type domain cast spellings (`value as T::D` and
/// `value as D`) with the named-delta replacement (`as +D` or `as T +D`).
fn reject_retired_domain_type_cast(
    _source: &crate::source_resolved::SymbolResolvedTrees,
    program: &TypedTrees,
    cast_handle: crate::source_state::expression::ExpressionHandle,
    target_type: TypeReferenceHandle,
) -> Result<(), Diagnostic> {
    let (name, symbol) = match program.type_reference_table.type_reference(target_type) {
        TypeReferenceNode::Named { name, symbol, .. } => (name.as_str(), *symbol),
        TypeReferenceNode::Generic {
            base_name,
            base_symbol,
            ..
        } => (base_name.as_str(), *base_symbol),
        _ => return Ok(()),
    };
    if symbol.is_valid() && program.symbols.get(symbol).kind != symbols::SymbolKind::Domain {
        return Ok(());
    }
    let exact_domain = program
        .domain_definitions()
        .iter()
        .any(|definition| definition.name.as_str() == name);
    let split = name.split_once("::");
    let carrier_and_domain = split.filter(|(carrier, domain)| {
        let is_policy = matches!(*domain, "Wrapping" | "Saturating" | "Trapping")
            && matches!(
                *carrier,
                "i8" | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "isize"
                    | "usize"
            );
        is_policy
            || program
                .domain_definitions()
                .iter()
                .any(|definition| definition.name.as_str() == *domain)
    });
    if !exact_domain && carrier_and_domain.is_none() {
        return Ok(());
    }
    let message = if let Some((carrier, domain)) = split {
        format!(
            "the whole-type domain cast `as {name}` is retired; add a domain with `as +{domain}`, \
             or change carrier and add a domain with `as {carrier} +{domain}`",
        )
    } else {
        format!("the whole-type domain cast `as {name}` is retired; add a domain with `as +{name}`",)
    };
    let span = program.expression_table.source_span(cast_handle);
    let mut diagnostic = Diagnostic::error(message)
        .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid);
    if span.span.start < span.span.end {
        diagnostic = diagnostic.with_source_span(span);
    }
    Err(diagnostic)
}
