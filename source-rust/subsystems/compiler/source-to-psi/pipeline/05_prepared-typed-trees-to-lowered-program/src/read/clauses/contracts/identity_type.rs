//! The explicit type of Identity retains the same nested declarations that
//! name resolution attached to the call. Its arguments select the carrier
//! of both subjects, even when two record applications share their head.
use super::*;
use crate::read::refuse_at;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBinding, StaticMachineBindingValue,
};
use crate::source_state::type_identity::TypeIdentityRequest;
use source_text::SourceSpan;
use symbols::SymbolKind;

impl Program<'_> {
    /// Match the type written at this call in the template with the carrier
    /// in its copy, including binders nested inside a nominal application.
    pub(super) fn specialized_identity_type(
        &self,
        id: MachineId,
        owner: SymbolHandle,
        call: &TableCallExpression,
        copied: TypeReferenceHandle,
        applied: bool,
    ) -> Checked<Option<(TypeReferenceHandle, StaticMachineApplicationHandle)>> {
        let typed = self.typed;
        let expressions = &typed.expression_table;
        for instance in [owner, typed.symbols.get(owner).parent] {
            let Some(instantiation) = typed.machine_instantiation(instance).ok().flatten() else {
                continue;
            };
            let template = instantiation.template();
            let declarations = typed
                .machine_by_symbol(template)
                .into_iter()
                .flat_map(|machine| {
                    typed
                        .machine_states(machine)
                        .iter()
                        .map(move |state| (machine, state))
                })
                .chain(typed.machine_states_named(template));
            let mut pending = Vec::new();
            for (machine, state) in declarations {
                for contracts in [machine.contracts, state.contracts] {
                    for contract in typed.signature_contracts.span_or_empty(contracts) {
                        pending.extend(
                            typed
                                .proof_facts
                                .span_or_empty(contract.facts)
                                .iter()
                                .filter_map(|fact| fact.as_expression().copied()),
                        );
                    }
                }
            }
            while let Some(handle) = pending.pop() {
                if !expressions.expression_is_valid(handle) {
                    continue;
                }
                let node = expressions.expression(handle);
                if let ExpressionNode::Call(written) = node
                    && written.authored_call_selection == call.authored_call_selection
                    && written.target_symbol == call.target_symbol
                    && let [argument] = written.machine_arguments.as_ref()
                    && typed.contains_type_reference(argument.type_reference)
                {
                    let authored = argument.type_reference;
                    let application = instantiation.binding_application();
                    let substitutions: Vec<_> = expressions
                        .static_machine_application_bindings(application)
                        .iter()
                        .filter_map(|binding| match binding.value {
                            StaticMachineBindingValue::Type(supplied) => {
                                Some((binding.parameter, supplied))
                            }
                            _ => None,
                        })
                        .collect();
                    // A bare binder has no declaration-selection row. Its
                    // actual must come from this specialization's bindings.
                    if !applied
                        && !matches!(typed.type_reference_table.type_reference(authored),
                        TypeReferenceNode::Named {symbol, ..} if substitutions.iter().any(|(parameter, _)| parameter == symbol))
                    {
                        return Ok(None);
                    }
                    let expected =
                        typed.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
                            substitutions: &substitutions,
                            ..TypeIdentityRequest::ordinary(authored)
                        });
                    if typed.normalized_type_identity(copied) != expected {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "Identity differs from its specialized written carrier",
                            ),
                        ));
                    }
                    return Ok(Some((authored, application)));
                }
                typed.expression_children(node, |child| pending.push(child));
            }
        }
        Ok(None)
    }

    pub(super) fn check_identity_type_application(
        &self,
        id: MachineId,
        reference: TypeReferenceHandle,
        bindings: &[StaticMachineBinding],
        call: SourceSpan,
        head: SourceSpan,
        mut selections: Vec<(SourceSpan, SymbolHandle)>,
    ) -> Checked<()> {
        let unavailable = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        selections.sort_unstable_by_key(|(source, _)| source.span.start);
        let mut selections = selections.into_iter();
        let mut previous_end = head.span.end;
        let mut first = true;
        let mut pending = vec![reference];
        while let Some(next) = pending.pop() {
            if !typed.contains_type_reference(next) {
                return Err(unavailable("Identity has an unavailable nested type"));
            }
            let symbol = match typed.type_reference_table.type_reference(next) {
                TypeReferenceNode::Named { symbol, .. } => *symbol,
                TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    let definition = typed
                        .unique_data_definition_by_symbol(*base_symbol)
                        .ok_or_else(|| unavailable("Identity needs a nominal data application"))?;
                    let parameters = typed.data_type_parameters(definition);
                    let arguments = typed
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    if !lifetime_arguments.is_empty()
                        || !definition.lifetime_parameters.is_empty()
                        || arguments.is_empty()
                        || parameters.len() != arguments.len()
                        || parameters
                            .iter()
                            .any(|parameter| parameter.kind != TypeParameterKind::Type)
                    {
                        return Err(unavailable(
                            "Identity needs the complete declared type argument tuple",
                        ));
                    }
                    pending.extend(arguments.iter().rev().copied());
                    *base_symbol
                }
                _ => {
                    return Err(unavailable(
                        "Identity has an unsupported nested type argument",
                    ));
                }
            };
            if !typed.symbols.symbols().nodes().is_valid(symbol) {
                return Err(unavailable(
                    "Identity has an unavailable nested declaration",
                ));
            }
            if std::mem::take(&mut first) {
                continue;
            }
            if typed.symbols.get(symbol).kind == SymbolKind::TypeParameter {
                if !self.scope.iter().any(|(parameter, _)| *parameter == symbol)
                    && !bindings.iter().any(|binding| {
                        binding.parameter == symbol
                            && matches!(binding.value, StaticMachineBindingValue::Type(_))
                    })
                {
                    return Err(unavailable(
                        "Identity has a type parameter outside its written scope",
                    ));
                }
                continue;
            }
            let Some((source, selected)) = selections.next() else {
                return Err(unavailable("Identity is missing a nested type selection"));
            };
            if source.source_id != call.source_id
                || source.span.start < previous_end
                || source.span.start >= source.span.end
                || source.span.end > call.span.end
                || selected != symbol
            {
                return Err(unavailable("Identity changed a nested type selection"));
            }
            previous_end = source.span.end;
        }
        if selections.next().is_some() {
            return Err(unavailable("Identity has an extra nested type selection"));
        }
        Ok(())
    }
}
