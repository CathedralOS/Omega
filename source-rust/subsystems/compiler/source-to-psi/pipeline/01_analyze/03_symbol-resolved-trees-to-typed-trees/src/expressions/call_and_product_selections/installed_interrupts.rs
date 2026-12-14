use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
use crate::expressions::expression::lower_static_machine_argument;
use crate::source_resolved as resolved;
use crate::source_state::expression::InstalledInterruptOperationRequest;
use diagnostics::{Diagnostic, TypingRefusalKind};
use language_core::sealed_intrinsics::SealedIntrinsic;
use language_core::static_interrupts::StaticInterruptOperation;
use symbols::SymbolKind;

pub(crate) fn lower_request(
    program: Option<&resolved::SymbolResolvedTrees>,
    target_trees: &mut crate::source_state::TypedTrees,
    exposure: Option<SelectionExposure>,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    target_symbol: symbols::SymbolHandle,
    machine_arguments: &[resolved::expression::StaticMachineArgument],
) -> Result<Option<InstalledInterruptOperationRequest>, Diagnostic> {
    let Some(program) = program else {
        return Ok(None);
    };
    if !program.symbols.symbols().nodes().is_valid(target_symbol) {
        return Ok(None);
    }
    let target = program.symbols.get(target_symbol);
    let owner_symbol = match target.kind {
        SymbolKind::Machine => target_symbol,
        SymbolKind::State => target.parent,
        _ => return Ok(None),
    };
    let Some(owner) = program.machines.unique_by_symbol(owner_symbol) else {
        return Ok(None);
    };
    if program
        .symbols
        .sealed_declaration(owner.symbol, owner.name.as_str())
        != Some(SealedIntrinsic::StaticInterrupt(
            StaticInterruptOperation::Install,
        ))
    {
        return Ok(None);
    }
    if target.kind == SymbolKind::State
        && program
            .machine_state_handles(owner.states)
            .first()
            .map(|entry| program.machine_state(*entry).symbol)
            != Some(target_symbol)
    {
        return Err(
            Diagnostic::error("interrupt installation lost its exact declaration's entry")
                .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt),
        );
    }
    let [registrar, timer_slot, ..] = machine_arguments else {
        return Err(Diagnostic::error(
            "interrupt installation needs its exact registrar application and timer slot",
        )
        .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt));
    };
    if registrar.const_literal.is_some() || registrar.evidence_projection.is_some() {
        return Err(Diagnostic::error(
            "interrupt installation requires a registrar declaration, not a value or evidence projection",
        )
        .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt));
    }
    let mut continuation = registrar;
    while let Some(application) = &continuation.application
        && application.member.is_valid()
    {
        continuation = crate::tables::resolved_expressions(program)
            .static_member(application.member)
            .ok_or_else(|| {
                Diagnostic::error("interrupt registrar member has no owning resolved record")
                    .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt)
            })?;
    }
    let registrar_selection = if let Some((first, last)) =
        continuation.path.first().zip(continuation.path.last())
    {
        let span = source_text::SourceSpan::new(
            first.source_span().source_id,
            source_text::Span::new(first.source_span().span.start, last.source_span().span.end),
        );
        let mut matches = occurrences.iter().copied().filter(|occurrence| {
        program.authored_declaration_selections().get(*occurrence).is_some_and(|selection| {
            selection.source_span() == span
                && selection.kind() == crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticArgument
        })
    });
        let selected = matches.next();
        if matches.next().is_some() || (first.is_source_backed() && selected.is_none()) {
            return Err(Diagnostic::error(
                "interrupt registrar lost its unique authored requirement selection",
            )
            .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt)
            .with_source_span(span));
        }
        selected
    } else {
        None
    };
    let selected = registrar
        .signature_free_requirement
        .as_deref()
        .copied()
        .ok_or_else(|| {
            Diagnostic::error(
                "interrupt registrar lost its prepared signature-free requirement selection",
            )
            .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt)
        })?
        .map_err(|reason| {
            Diagnostic::error(format!(
                "internal compiler error: cannot resolve interrupt registrar declaration: {reason:?}"
            ))
            .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt)
        })?;
    let registrar_trait = selected.trait_definition;
    let mut registrar =
        lower_static_machine_argument(Some(program), target_trees, exposure, registrar)?;
    let mut member_handle = registrar
        .application
        .as_ref()
        .map(|application| application.member)
        .unwrap_or_default();
    if !member_handle.is_valid() {
        registrar.symbol = selected.requirement;
    } else {
        registrar.symbol = selected.trait_definition;
        loop {
            let member = target_trees
                .expression_table
                .static_member_mut(member_handle)
                .ok_or_else(|| {
                    Diagnostic::error("interrupt registrar member has no owning typed record")
                        .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt)
                })?;
            let next = member
                .application
                .as_ref()
                .map(|application| application.member)
                .unwrap_or_default();
            if !next.is_valid() {
                member.symbol = selected.requirement;
                break;
            }
            member_handle = next;
        }
    }
    if !timer_slot.symbol.is_valid()
        || program.symbols.get(timer_slot.symbol).kind != SymbolKind::Conformance
        || timer_slot.const_literal.is_some()
        || timer_slot.evidence_projection.is_some()
    {
        return Err(Diagnostic::error(
            "interrupt installation must identify one exact private callback slot conformance",
        )
        .with_refusal_kind(TypingRefusalKind::InvalidInstalledInterrupt));
    }
    Ok(Some(InstalledInterruptOperationRequest {
        prepared: None,
        registrar_selection,
        registrar_trait,
        registrar,
        timer_slot: lower_static_machine_argument(
            Some(program),
            target_trees,
            exposure,
            timer_slot,
        )?,
    }))
}
