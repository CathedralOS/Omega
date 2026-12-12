//! Resolve references to alias members and retain their checked carrier and index applications.
use crate::source_resolved as resolved;
use diagnostics::Diagnostic;

#[derive(Debug, Clone)]
pub(crate) struct ExpandedDomainReference {
    pub(crate) symbol: symbols::SymbolHandle,
    pub(crate) path: Vec<resolved::name::DiagnosticName>,
    pub(crate) carrier: Option<crate::source_state::types::TypeReferenceHandle>,
    pub(crate) application: Option<(
        semantic_vocabulary::SemanticDomainId,
        Vec<crate::source_state::types::TypeReferenceHandle>,
    )>,
}

/// A fixed alias supplies the implicit carrier of each direct member even
/// when no type or cast mentions the alias. Explicit indices still need
/// their own authored arguments.
pub(crate) fn prepare_domain_applications(
    source: &resolved::SymbolResolvedTrees,
    program: &mut crate::source_state::TypedTrees,
    first: usize,
) -> Result<(), Diagnostic> {
    use super::domain_constraints::{AliasForm, normalize_written_domains};
    use crate::source_state::domain::{index_argument_is_closed, index_parameters};
    // Bind every carrier constraint to its declaration before expanding any
    // alias. A carrier may name an alias over a different qualified carrier
    // that appears later in the source.
    let cohort = first..program.domain_definitions().len();
    for position in cohort.clone() {
        let carrier = program.domain_definitions().at(position).target_type;
        normalize_written_domains(source, program, carrier, AliasForm::Selected)?;
    }
    let mut members = Vec::new();
    for position in cohort.clone() {
        let definition = program.domain_definitions().at(position);
        let Some(alias) = &definition.alias else {
            continue;
        };
        let carrier = definition.target_type;
        if !definition.type_parameters.is_empty() || !index_argument_is_closed(program, carrier) {
            continue;
        }
        members.clear();
        members.extend(
            alias
                .constituents
                .iter()
                .enumerate()
                .filter_map(|(ordinal, edge)| {
                    let member = program.domain_definition(edge.domain_symbol)?;
                    index_parameters(program, member)
                        .is_empty()
                        .then_some((ordinal, member.symbol))
                }),
        );
        if members.is_empty() {
            continue;
        }
        let row = program.roots.domain_definitions.handle_at(position as u32);
        for &(ordinal, member) in &members {
            let identity = program.retain_domain_application(member, carrier, &[])?;
            program
                .tables
                .domain_definitions
                .get_mut(row)
                .alias
                .as_mut()
                .expect("the direct members came from this alias")
                .constituents[ordinal]
                .semantic_domain = identity;
        }
    }
    for position in cohort {
        let carrier = program.domain_definitions().at(position).target_type;
        normalize_written_domains(source, program, carrier, AliasForm::Expanded)?;
    }
    Ok(())
}
fn applied_reference(
    source: &resolved::SymbolResolvedTrees,
    typed: &crate::source_state::TypedTrees,
    member: &crate::source_state::domain::DomainDefinition,
    identity: semantic_vocabulary::SemanticDomainId,
) -> Result<ExpandedDomainReference, Diagnostic> {
    let arguments = typed
        .domain_arguments_for_instance(member.symbol, identity)
        .ok_or_else(|| {
            Diagnostic::error("domain alias member lacks its complete application")
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasInvalid)
        })?;
    let (carrier, indices) = if crate::source_state::domain::has_generic_carrier(typed, member) {
        let (carrier, indices) = arguments.split_first().ok_or_else(|| {
            Diagnostic::error("domain alias member is missing its base type argument")
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasInvalid)
        })?;
        (*carrier, indices)
    } else {
        (member.target_type, arguments)
    };
    let declaration = source
        .domain_definition_by_symbol(member.symbol)
        .ok_or_else(|| {
            Diagnostic::error("domain alias member lacks its resolved declaration")
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasInvalid)
        })?;
    Ok(ExpandedDomainReference {
        symbol: member.symbol,
        path: vec![declaration.name.clone()],
        carrier: Some(carrier),
        application: Some((identity, indices.to_vec())),
    })
}

/// Use the retained application as soon as its declarations are typed.
/// Earlier source clauses can still require the resolved declaration edges.
pub(crate) fn expand_domain_reference(
    program: &resolved::SymbolResolvedTrees,
    typed: &crate::source_state::TypedTrees,
    symbol: symbols::SymbolHandle,
    path: Vec<resolved::name::DiagnosticName>,
) -> Result<Vec<ExpandedDomainReference>, Diagnostic> {
    fn expand(
        program: &resolved::SymbolResolvedTrees,
        typed: &crate::source_state::TypedTrees,
        symbol: symbols::SymbolHandle,
        path: Vec<resolved::name::DiagnosticName>,
        stack: &mut Vec<symbols::SymbolHandle>,
        visited: &mut Vec<symbols::SymbolHandle>,
        out: &mut Vec<ExpandedDomainReference>,
    ) -> Result<(), Diagnostic> {
        if let Some(cycle_start) = stack.iter().position(|candidate| *candidate == symbol) {
            let cycle = stack[cycle_start..]
                .iter()
                .copied()
                .chain(std::iter::once(symbol))
                .filter_map(|candidate| program.domain_definition_by_symbol(candidate))
                .map(|domain| domain.name.to_string())
                .collect::<Vec<_>>()
                .join(" -> ");
            return Err(Diagnostic::error(format!("domain alias cycle: {cycle}"))
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasCycle));
        }
        let declaration = program.domain_definition_by_symbol(symbol);
        let Some((domain, alias)) =
            declaration.and_then(|domain| domain.alias.as_ref().map(|alias| (domain, alias)))
        else {
            let carrier = stack
                .last()
                .and_then(|alias| typed.domain_definition(*alias))
                .map(|alias| alias.target_type);
            out.push(ExpandedDomainReference {
                symbol,
                path,
                carrier,
                application: None,
            });
            return Ok(());
        };
        if visited.contains(&symbol) {
            return Ok(());
        }
        visited.push(symbol);
        if alias.constituents.is_empty() {
            return Err(Diagnostic::error(format!(
                "domain alias `{}` must name at least one constituent",
                domain.name
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasInvalid));
        }

        stack.push(symbol);
        for constituent in &alias.constituents {
            let constituent_path = program.domain_path_members(constituent.domain).to_vec();
            expand(
                program,
                typed,
                constituent.domain_symbol,
                constituent_path,
                stack,
                visited,
                out,
            )?;
        }
        if let Some(declaration) = typed.domain_definition(symbol) {
            for (required, identity) in
                crate::source_state::domain::inherited_domain_applications(typed, declaration)
            {
                let Some(member) = typed.domain_definition(required) else {
                    return Err(
                        Diagnostic::error("inherited domain lacks a typed declaration")
                            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAliasInvalid),
                    );
                };
                if member.alias.is_some() {
                    let written =
                        program
                            .domain_definition_by_symbol(required)
                            .ok_or_else(|| {
                                Diagnostic::error("inherited alias lacks a resolved declaration")
                                    .with_refusal_kind(
                                        diagnostics::TypingRefusalKind::DomainAliasInvalid,
                                    )
                            })?;
                    expand(
                        program,
                        typed,
                        required,
                        vec![written.name.clone()],
                        stack,
                        visited,
                        out,
                    )?;
                } else {
                    let identity = if !identity.is_valid() && member.type_parameters.is_empty() {
                        member.semantic_id
                    } else {
                        identity
                    };
                    out.push(applied_reference(program, typed, member, identity)?);
                }
            }
        }
        stack.pop();
        Ok(())
    }

    if !program
        .domain_definition_by_symbol(symbol)
        .is_some_and(|domain| domain.alias.is_some())
    {
        return Ok(vec![ExpandedDomainReference {
            symbol,
            path,
            carrier: None,
            application: None,
        }]);
    }
    if typed
        .domain_definition(symbol)
        .is_some_and(|declaration| declaration.alias.is_some())
        && let Ok(members) = crate::source_state::domain::expanded_alias_members(typed, symbol)
    {
        return members
            .into_iter()
            .map(|(member, identity)| applied_reference(program, typed, member, identity))
            .collect();
    }
    let mut members = Vec::new();
    expand(
        program,
        typed,
        symbol,
        path,
        &mut Vec::new(),
        &mut Vec::new(),
        &mut members,
    )?;
    if members.len() > 1 {
        let mut seen = Vec::with_capacity(members.len());
        members.retain(|member| {
            if !member.symbol.is_valid() {
                return true;
            }
            let key = (
                (member.symbol.arena_index(), member.symbol.generation()),
                member.application.as_ref().map(|(identity, _)| *identity),
                member
                    .carrier
                    .map(|carrier| (carrier.arena_index(), carrier.generation())),
            );
            match seen.binary_search(&key) {
                Ok(_) => false,
                Err(pos) => {
                    seen.insert(pos, key);
                    true
                }
            }
        });
    }
    Ok(members)
}
