use crate::source_resolved as resolved;
use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};
use source_text::SourceSpan;

pub(crate) fn check_declaration(
    source: &resolved::SymbolResolvedTrees,
    declaration: symbols::SymbolHandle,
    declaration_source: SourceSpan,
    reference: SourceSpan,
) -> Result<(), Diagnostic> {
    if !source.symbols.symbols().nodes().is_valid(declaration) {
        return Err(
            Diagnostic::error("type alias application has a stale declaration")
                .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
                .with_source_span(reference),
        );
    }
    if source.symbols.get(declaration).kind != symbols::SymbolKind::TypeAlias {
        return Err(Diagnostic::error(
            "type alias application does not rejoin its selected source declaration",
        )
        .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
        .with_source_span(reference));
    }
    let selected_source = source.symbols.symbol_source_span(declaration).or_else(|| {
        if source.symbols.source_map().is_some() {
            return None;
        }
        source
            .type_aliases
            .retained_records()
            .find(|alias| alias.symbol == declaration)
            .map(|alias| alias.name.source_span())
    });
    if selected_source != Some(declaration_source) {
        return Err(Diagnostic::error(
            "type alias application does not rejoin its selected source declaration",
        )
        .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
        .with_source_span(reference));
    }
    Ok(())
}

pub(crate) fn retain_application(
    source: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    expansion: typed::types::TypeReferenceHandle,
    application: typed::types::TypeReferenceHandle,
    declaration_source: SourceSpan,
    reference: SourceSpan,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    use typed::types::TypeReferenceNode;
    let declaration = match target.type_reference_table.type_reference(application) {
        TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
        TypeReferenceNode::Named { symbol, .. } => *symbol,
        _ => {
            return Err(
                Diagnostic::error("type alias application lost its declaration head")
                    .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid),
            );
        }
    };
    check_declaration(source, declaration, declaration_source, reference)?;
    let (arguments, lifetime_arguments) =
        match target.type_reference_table.type_reference(application) {
            TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } => (*arguments, lifetime_arguments.clone()),
            TypeReferenceNode::Named { .. } => (arena::HandleSpan::empty(), Vec::new()),
            _ => unreachable!("declaration head checked above"),
        };
    let supplied_operand_owner = target
        .type_reference_table
        .operand_lifetime_owner(application);
    let instance = target.type_reference_table.fresh_occurrence(expansion);
    target.type_reference_table.retain_type_alias_application(
        typed::type_aliases::TypeAliasApplication {
            instance,
            application,
            declaration,
            declaration_source,
            reference,
            arguments,
            lifetime_arguments,
            supplied_operand_owner,
        },
    );
    Ok(instance)
}

/// Substitution may erase an argument from the result entirely. Judge the
/// retained application once the cohort has complete type declarations.
pub(crate) fn check_applications(
    program: &mut typed::TypedTrees,
    completed_references: usize,
) -> Result<(), Diagnostic> {
    use typed_trees::static_operand_binding::{Stop, type_argument_meets_bounds};
    let mut applications = program
        .type_reference_table
        .type_alias_applications_after(completed_references)
        .peekable();
    if applications.peek().is_none() {
        return Ok(());
    }
    let mut pending = Vec::new();
    let aliases = program.type_aliases();
    let alias_index: Option<Vec<((u32, u32), usize)>> = if aliases.len() > 8 {
        let mut entries: Vec<_> = aliases
            .iter()
            .enumerate()
            .map(|(alias_position, alias)| {
                (
                    (alias.symbol.arena_index(), alias.symbol.generation()),
                    alias_position,
                )
            })
            .collect();
        if !entries.is_sorted_by_key(|(key, _)| *key) {
            entries.sort_unstable_by_key(|(key, _)| *key);
        }
        Some(entries)
    } else {
        None
    };
    let mut const_parameters = Vec::new();
    for application in applications {
        let site = application.reference;
        let alias = match &alias_index {
            Some(entries) => entries
                .binary_search_by_key(
                    &(
                        application.declaration.arena_index(),
                        application.declaration.generation(),
                    ),
                    |(key, _)| *key,
                )
                .ok()
                .map(|entry_position| &aliases[entries[entry_position].1]),
            None => aliases
                .iter()
                .find(|alias| alias.symbol == application.declaration),
        }
        .ok_or_else(|| {
            crate::unavailable_judgment("selected type alias declaration").with_source_span(site)
        })?;
        let formals = program
            .data_type_parameters
            .span(alias.type_parameters)
            .ok_or_else(|| {
                crate::unavailable_judgment("declared type alias parameters").with_source_span(site)
            })?;
        let actuals = program
            .type_reference_table
            .type_reference_handles(application.arguments);
        if actuals.len() != formals.len()
            || application.lifetime_arguments.len() != alias.lifetime_parameters.len()
        {
            return Err(Diagnostic::error(
                "type alias application does not supply its declared arguments",
            )
            .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
            .with_source_span(site));
        }
        // An argument copied across a substitution retains its supplier.
        // Other authored occurrences acquire their owning header when typing finishes it.
        let supplying_owner = if application.supplied_operand_owner.is_valid() {
            application.supplied_operand_owner
        } else {
            let from_application = program
                .type_reference_table
                .operand_lifetime_owner(application.application);
            if from_application.is_valid() {
                from_application
            } else {
                program
                    .type_reference_table
                    .operand_lifetime_owner(application.instance)
            }
        };
        typed_trees::data_applications::check_supplied_lifetimes(
            program,
            application.application,
            supplying_owner,
            &application.lifetime_arguments,
        )
        .map_err(|reason| {
            Diagnostic::error(format!("type alias {reason}"))
                .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
                .with_source_span(site)
        })?;
        let mut const_parameters_populated = false;
        for (position, (formal, actual)) in formals.iter().zip(actuals).enumerate() {
            if matches!(formal.kind, typed::data::TypeParameterKind::Const { .. }) {
                if !const_parameters_populated {
                    const_parameters.clear();
                    const_parameters.extend(formals.iter().cloned());
                    const_parameters_populated = true;
                }
                if let Some(request) =
                    super::const_arguments::closed_applications::alias_const_argument_request(
                        program,
                        alias.symbol,
                        formal,
                        *actual,
                        &const_parameters,
                        actuals,
                    )
                    .map_err(|error| error.with_source_span(site))?
                {
                    pending.push((supplying_owner, *actual, site, request));
                }
                continue;
            }
            if formal.kind != typed::data::TypeParameterKind::Type {
                continue;
            }
            if program.type_argument_names_value(*actual) {
                return Err(Diagnostic::error(format!(
                    "type alias argument {} requires a type but was supplied a value",
                    position + 1
                ))
                .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
                .with_source_span(site));
            }
            if let typed::types::TypeReferenceNode::Named { symbol, name } =
                program.type_reference_table.type_reference(*actual)
                && !program.symbols.symbols().nodes().is_valid(*symbol)
            {
                return Err(Diagnostic::error(format!(
                    "type alias argument {} requires a type declaration for `{}`",
                    position + 1,
                    name.as_str(),
                ))
                .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
                .with_source_span(site));
            }
            typed_trees::data_applications::check_type_argument(program, *actual, supplying_owner)
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid)
                        .with_source_span(site)
                })?;
            type_argument_meets_bounds(program, formal, *actual).map_err(|stop| {
                match stop {
                    Stop::Rejected(reason) => Diagnostic::error(reason)
                        .with_refusal_kind(TypingRefusalKind::TypeAliasApplicationInvalid),
                    Stop::Unserved(reason) => crate::unavailable_judgment(&reason),
                    Stop::Defect(reason) => crate::unavailable_judgment(reason),
                }
                .with_source_span(site)
            })?;
        }
    }
    let mut owners = None;
    let cohort = crate::lowerer::TypingCohort::with_type_references(completed_references);
    for (owner, argument, site, request) in pending {
        super::const_arguments::closed_applications::defer_to_holders(
            program,
            &cohort,
            &mut owners,
            owner,
            &[argument],
            request,
            crate::unavailable_judgment("evaluated const argument for a transparent type alias")
                .with_source_span(site),
        )?;
    }
    Ok(())
}
