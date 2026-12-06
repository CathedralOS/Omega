/*
Call result typing, captured product operands, construction destinations, build
and product selections, installed interrupts, and qualification casts.
*/

/// Whether the call the author wrote named a declared operation of the
/// toolchain Build prelude that typing replaces with a call of the Build
/// protocol.
///
/// `Build::exclude_crash(builder, cause)` and the Product queries are
/// declared prelude machines, so name resolution answers the authored call
/// with that declaration. Typing then spells the protocol requirement that
/// carries the request (the prelude: "typing normalizes the declaration to
/// the authenticated selection protocol"). The two are different
/// declarations and both answers are true: the record keeps what the author
/// named, and the generated call is not that call.
pub(crate) fn names_replaced_prelude_operation(
    program: &crate::source_state::TypedTrees,
    occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    target: symbols::SymbolHandle,
) -> bool {
    let Some(selected) = program
        .authored_declaration_selections()
        .get(occurrence)
        .and_then(|selection| selection.target().as_resolved().copied())
        .map(|resolved| resolved.selected_symbol())
    else {
        return false;
    };
    let authored_declaration = if program.symbols.get(selected).kind == symbols::SymbolKind::State {
        program.symbols.get(selected).parent
    } else {
        selected
    };
    let core_query = match program.core_vocabulary(authored_declaration) {
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::Parameter,
        )) => Some("describe_parameter"),
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::Field,
        )) => Some("describe_field"),
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::CaseOf,
        )) => Some("describe_case"),
        _ => None,
    };
    selected != target
        && (program.symbols.is_build_prelude_symbol(selected)
            || core_query.is_some_and(|name| {
                program.symbols.name(target) == name
                    && crate::source_symbols::is_build_protocol(
                        &program.symbols,
                        program.symbols.get(target).parent,
                        language_core::build_protocol::SELECTION_PROTOCOL,
                    )
            }))
        && program.symbols.is_build_prelude_symbol(target)
        // The protocol call targets a requirement: a member of a trait.
        // The symbol table says so before the typed trees hold the trait.
        && program.symbols.get(program.symbols.get(target).parent).kind
            == symbols::SymbolKind::Trait
}

/// A rewrite that already selected an exact declaration must retain that
/// answer on the original call occurrence. An unresolved different question
/// or a contradictory earlier answer remains an error.
///
/// Returns whether the occurrence is the generated call's own selection. It
/// is not when the author named a declared prelude operation the rewrite
/// replaces (`names_replaced_prelude_operation`): the record is left as the
/// author's answer and the generated call carries no selection.
pub(crate) fn bind_generated_call_selection(
    program: &mut crate::source_state::TypedTrees,
    occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    target: symbols::SymbolHandle,
) -> Result<bool, diagnostics::Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Late;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    let selections = program.authored_declaration_selections();
    let selection = selections.get(occurrence).ok_or_else(|| {
        diagnostics::Diagnostic::error("rewritten call lost its original selection record")
            .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
    })?;
    let source_span = selection.source_span();
    let refused = |reason: &str| {
        diagnostics::Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
            .with_source_span(source_span)
    };
    if selection.kind() != crate::declaration_selection::AuthoredDeclarationSelectionKind::Call {
        return Err(refused(
            "rewritten call does not own a call selection record",
        ));
    }
    match selection.target() {
        Target::LateBound(Late::CheckedCall) => program
            .finalize_authored_declaration_selection(occurrence, Late::CheckedCall, target)
            .map(|()| true)
            .map_err(|error| {
                refused(&format!(
                    "rewritten call cannot retain its selected declaration: {error:?}"
                ))
            }),
        Target::Resolved(selected) if selected.selected_symbol() == target => Ok(true),
        Target::Resolved(_) if names_replaced_prelude_operation(program, occurrence, target) => {
            Ok(false)
        }
        _ => Err(refused(
            "rewritten call contradicts its original selection record",
        )),
    }
}

pub(crate) mod build_selections;

pub(crate) mod call_results;

pub(crate) mod capture_product_operands;

pub(crate) mod construction_destinations;

pub(crate) mod installed_interrupts;

pub(crate) mod product_queries;

pub(crate) mod product_selections;

pub(crate) mod qualification_casts;
