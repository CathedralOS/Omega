use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic as Intrinsic;
use crate::declaration_selection::BuildOperation;
use crate::source_state::{
    AuthoredDeclarationSelectionKind, AuthoredDeclarationSelectionLateBinding as Binding,
    AuthoredDeclarationSelectionOccurrenceId, AuthoredDeclarationSelectionTarget as Target,
    TypedTrees,
};
use crate::tables::expression_table;
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) fn finalize_provider_default_calls_in_cohort(
    typed: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
) -> Result<(), Diagnostic> {
    for position in cohort.typed_machines..typed.machines().len() {
        let machine = typed.machines().at(position);
        if machine.name.as_str().ends_with("::provider_defaults")
            && machine.purpose != crate::source_state::machine::MachinePurpose::ProviderDefaults
        {
            typed.machine_mut(position).purpose =
                crate::source_state::machine::MachinePurpose::ProviderDefaults;
        }
    }
    let mut occurrences = Vec::new();
    for (ordinal, machine) in typed.machines().iter().enumerate() {
        if cohort.owns_machine(ordinal, machine.symbol)
            && machine.purpose == crate::source_state::machine::MachinePurpose::ProviderDefaults
        {
            collect_provider_default_call_occurrences(typed, machine, &mut occurrences);
        }
    }
    for occurrence in occurrences {
        if typed
            .authored_declaration_selections()
            .get(occurrence)
            .is_some_and(|selection| {
                selection.target() == Target::Intrinsic(Intrinsic::BuildProviderSelection)
            })
        {
            continue;
        }
        typed
            .finalize_authored_intrinsic_selection(
                occurrence,
                Binding::CheckedCall,
                Intrinsic::BuildProviderSelection,
            )
            .map_err(|error| {
                Diagnostic::error(format!(
                    "provider-default call lost its authored selection custody: {error:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
            })?;
    }
    Ok(())
}

fn collect_provider_default_call_occurrences(
    typed: &TypedTrees,
    machine: &crate::source_state::machine::Machine,
    occurrences: &mut Vec<AuthoredDeclarationSelectionOccurrenceId>,
) {
    for state in typed.machine_states(machine) {
        for statement in typed.statement_table.statements(state.statement_nodes) {
            match statement {
                crate::source_state::statement::StatementNode::Call(call)
                    if crate::declaration_selection::is_unresolved_provider_selection_call(
                        call.target.as_str(),
                        call.target_symbol,
                    ) =>
                {
                    occurrences.extend(call.authored_call_selection);
                }
                crate::source_state::statement::StatementNode::Expression(expression)
                | crate::source_state::statement::StatementNode::Evaluate { expression, .. } => {
                    if let crate::source_state::expression::ExpressionNode::Call(call) =
                        typed.expression_table.expression(*expression)
                        && BuildOperation::from_call_target(call.target.as_str())
                            == Some(BuildOperation::ProviderSelection)
                        && !call.target_symbol.is_valid()
                    {
                        occurrences.extend(
                            expression_table(typed)
                                .authored_selection_occurrences(*expression)
                                .filter(|occurrence| {
                                    typed
                                        .authored_declaration_selections()
                                        .get(*occurrence)
                                        .is_some_and(|selection| {
                                            selection.kind()
                                                == AuthoredDeclarationSelectionKind::Call
                                        })
                                }),
                        );
                    }
                }
                _ => {}
            }
        }
    }
}
