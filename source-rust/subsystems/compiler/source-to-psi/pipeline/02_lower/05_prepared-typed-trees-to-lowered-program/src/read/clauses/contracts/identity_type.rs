//! The explicit type of Identity retains the same nested declarations that
//! name resolution attached to the call. Its arguments select the carrier
//! of both subjects, even when two record applications share their head.
#![deny(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::read::refuse_at;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::static_applications::{StaticMachineBinding, StaticMachineBindingValue};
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
    ) -> Checked<Option<(TypeReferenceHandle, Vec<StaticMachineBinding>)>> {
        let typed = self.typed;
        let expressions = &typed.expression_table;
        if let Some((_, definition)) = self.mathematical_definition(owner)
            && let Some(application) = &definition.application
        {
            let missing =
                || foreign_identity(id, "Identity lost its mathematical definition application");
            let (_, template) = self
                .mathematical_definition(application.template)
                .ok_or_else(missing)?;
            let parameters = typed.data_type_parameters.span_or_empty(template.binders);
            if parameters.len() != application.arguments.len()
                || parameters
                    .iter()
                    .any(|parameter| parameter.kind != TypeParameterKind::Type)
            {
                return Err(missing());
            }
            let body = match template.body {
                crate::source_state::mathematical::MathematicalBody::Definition(body)
                | crate::source_state::mathematical::MathematicalBody::DependentArrow {
                    body,
                    ..
                } => body,
                crate::source_state::mathematical::MathematicalBody::Assumption => {
                    return Err(missing());
                }
            };
            let bindings = parameters
                .iter()
                .zip(&application.arguments)
                .map(|(parameter, &reference)| StaticMachineBinding {
                    parameter: parameter.symbol,
                    value: StaticMachineBindingValue::Type(reference),
                })
                .collect();
            return self.identity_in_template(id, call, copied, applied, vec![body], bindings);
        }
        if let Some(instance) = self
            .predicate_instance
            .filter(|instance| instance.declaration == owner)
            && let Some(application) = typed.domain_application(owner, instance.identity)
        {
            let missing = || foreign_identity(id, "Identity lost its domain predicate application");
            let declaration = typed.domain_definition(owner).ok_or_else(missing)?;
            let parameters = typed.domain_type_parameters(declaration);
            if parameters.len() != application.arguments.len() {
                return Err(missing());
            }
            let bindings = parameters
                .iter()
                .zip(&application.arguments)
                .filter(|(parameter, _)| parameter.kind == TypeParameterKind::Type)
                .map(|(parameter, &reference)| StaticMachineBinding {
                    parameter: parameter.symbol,
                    value: StaticMachineBindingValue::Type(reference),
                })
                .collect();
            let facts = typed
                .proof_facts
                .span(declaration.facts)
                .ok_or_else(missing)?;
            let pending = facts
                .iter()
                .filter_map(|fact| fact.as_expression().copied())
                .collect();
            return self.identity_in_template(id, call, copied, applied, pending, bindings);
        }
        for instance in [owner, typed.symbols.get(owner).parent] {
            // A machine instantiation, or a trait requirement closed at an
            // implementation's arguments: both copy the template's call with
            // its binders replaced by their application's bindings.
            let mut pending = Vec::new();
            let mut trait_arguments = Vec::new();
            let (template, application) = match typed.machine_instantiation(instance).ok().flatten()
            {
                Some(instantiation) => (
                    instantiation.template(),
                    instantiation.binding_application(),
                ),
                None => match typed.closed_requirement_application(instance) {
                    Some(closed) => {
                        // The requirement's own signature writes the call.
                        if let Some(original) = typed
                            .trait_definition_by_symbol(closed.declaring_trait)
                            .and_then(|declaration| {
                                typed
                                    .trait_machine_signature_by_symbol(declaration, closed.template)
                            })
                        {
                            for contract in
                                typed.signature_contracts.span_or_empty(original.contracts)
                            {
                                pending.extend(
                                    typed
                                        .proof_facts
                                        .span_or_empty(contract.facts)
                                        .iter()
                                        .filter_map(|fact| fact.as_expression().copied()),
                                );
                            }
                        }
                        // The trait's own binders take the arguments
                        // the implementation supplies.
                        if let Some(scope) = self
                                .witness_conformance
                                .and_then(|conformance| typed.conformance_by_symbol(conformance))
                                .and_then(|conformance| {
                                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                                        typed,
                                        conformance,
                                    )
                                })
                                .and_then(|root| root.declaring_scope(typed, closed.declaring_trait))
                            {
                                for parameter in typed.trait_type_parameters(scope.declaration) {
                                    if parameter.kind == TypeParameterKind::Type {
                                        trait_arguments.push((
                                            parameter.symbol,
                                            scope.parameter_argument(typed, parameter.symbol),
                                        ));
                                    }
                                }
                            }
                        (closed.template, closed.application)
                    }
                    None => continue,
                },
            };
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
            if pending.is_empty() {
                continue;
            }
            let bindings = expressions
                .static_machine_application_bindings(application)
                .iter()
                .cloned()
                .chain(trait_arguments.into_iter().map(|(parameter, supplied)| {
                    StaticMachineBinding {
                        parameter,
                        value: StaticMachineBindingValue::Type(supplied),
                    }
                }))
                .collect();
            if let Some(matched) =
                self.identity_in_template(id, call, copied, applied, pending, bindings)?
            {
                return Ok(Some(matched));
            }
        }
        Ok(None)
    }

    /// Resolve the same source call in the declaration that was copied. A
    /// type argument supplied for a binder has no authored occurrence at
    /// that position, so compare its identity after applying the bindings.
    fn identity_in_template(
        &self,
        id: MachineId,
        call: &TableCallExpression,
        copied: TypeReferenceHandle,
        applied: bool,
        mut pending: Vec<ExpressionHandle>,
        bindings: Vec<StaticMachineBinding>,
    ) -> Checked<Option<(TypeReferenceHandle, Vec<StaticMachineBinding>)>> {
        let typed = self.typed;
        let expressions = &typed.expression_table;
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
                if !applied
                    && !matches!(
                        typed.type_reference_table.type_reference(authored),
                        TypeReferenceNode::Named { symbol, .. }
                            if bindings.iter().any(|binding| {
                                binding.parameter == *symbol
                                    && matches!(binding.value, StaticMachineBindingValue::Type(_))
                            })
                    )
                {
                    return Ok(None);
                }
                let substitutions: Vec<_> = bindings
                    .iter()
                    .filter_map(|binding| {
                        if let StaticMachineBindingValue::Type(reference) = binding.value {
                            Some((binding.parameter, reference))
                        } else {
                            None
                        }
                    })
                    .collect();
                let expected =
                    typed.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
                        substitutions: &substitutions,
                        ..TypeIdentityRequest::ordinary(authored)
                    });
                if !expected.is_valid() || typed.normalized_type_identity(copied) != expected {
                    return Err(foreign_identity(
                        id,
                        "Identity differs from its specialized written carrier",
                    ));
                }
                return Ok(Some((authored, bindings)));
            }
            typed.expression_children(node, |child| pending.push(child));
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
        let typed = self.typed;
        if selections.len() > 1 {
            selections.sort_unstable_by_key(|(source, _)| source.span.start);
        }
        let mut selections = selections.into_iter();
        if !typed.contains_type_reference(reference) {
            return Err(foreign_identity(
                id,
                "Identity has an unavailable nested type",
            ));
        }
        let mut pending: Vec<TypeReferenceHandle> =
            match typed.type_reference_table.type_reference(reference) {
                TypeReferenceNode::Named { symbol, .. } => {
                    if !typed.symbols.symbols().nodes().is_valid(*symbol) {
                        return Err(foreign_identity(
                            id,
                            "Identity has an unavailable nested declaration",
                        ));
                    }
                    if selections.next().is_some() {
                        return Err(foreign_identity(
                            id,
                            "Identity has an extra nested type selection",
                        ));
                    }
                    return Ok(());
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    if !typed.symbols.symbols().nodes().is_valid(*base_symbol) {
                        return Err(foreign_identity(
                            id,
                            "Identity has an unavailable nested declaration",
                        ));
                    }
                    let definition = typed
                        .unique_data_definition_by_symbol(*base_symbol)
                        .ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Contract("Identity needs a nominal data application"),
                            )
                        })?;
                    let parameters = typed.data_type_parameters(definition);
                    let arguments = typed
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    if lifetime_arguments.len() != definition.lifetime_parameters.len()
                        || (lifetime_arguments.is_empty() && arguments.is_empty())
                        || parameters.len() != arguments.len()
                    {
                        return Err(foreign_identity(
                            id,
                            "Identity needs the complete declared type argument tuple",
                        ));
                    }
                    if parameters
                        .iter()
                        .any(|parameter| parameter.kind != TypeParameterKind::Type)
                    {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "Identity needs the complete declared type argument tuple",
                            ),
                        ));
                    }
                    arguments.iter().rev().copied().collect()
                }
                TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("Identity has an unsupported nested type argument"),
                    ));
                }
            };
        let mut previous_end = head.span.end;
        while let Some(next) = pending.pop() {
            if !typed.contains_type_reference(next) {
                return Err(foreign_identity(
                    id,
                    "Identity has an unavailable nested type",
                ));
            }
            let symbol = match typed.type_reference_table.type_reference(next) {
                TypeReferenceNode::Named { symbol, .. } => *symbol,
                TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    if !typed.symbols.symbols().nodes().is_valid(*base_symbol) {
                        return Err(foreign_identity(
                            id,
                            "Identity has an unavailable nested declaration",
                        ));
                    }
                    let definition = typed
                        .unique_data_definition_by_symbol(*base_symbol)
                        .ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Contract("Identity needs a nominal data application"),
                            )
                        })?;
                    let parameters = typed.data_type_parameters(definition);
                    let arguments = typed
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    if lifetime_arguments.len() != definition.lifetime_parameters.len()
                        || (lifetime_arguments.is_empty() && arguments.is_empty())
                        || parameters.len() != arguments.len()
                    {
                        return Err(foreign_identity(
                            id,
                            "Identity needs the complete declared type argument tuple",
                        ));
                    }
                    if parameters
                        .iter()
                        .any(|parameter| parameter.kind != TypeParameterKind::Type)
                    {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "Identity needs the complete declared type argument tuple",
                            ),
                        ));
                    }
                    pending.extend(arguments.iter().rev().copied());
                    *base_symbol
                }
                TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("Identity has an unsupported nested type argument"),
                    ));
                }
            };
            if !typed.symbols.symbols().nodes().is_valid(symbol) {
                return Err(foreign_identity(
                    id,
                    "Identity has an unavailable nested declaration",
                ));
            }
            if typed.symbols.get(symbol).kind == SymbolKind::TypeParameter {
                if !self.scope.iter().any(|(parameter, _)| *parameter == symbol)
                    && !bindings.iter().any(|binding| {
                        binding.parameter == symbol
                            && matches!(binding.value, StaticMachineBindingValue::Type(_))
                    })
                {
                    return Err(foreign_identity(
                        id,
                        "Identity has a type parameter outside its written scope",
                    ));
                }
                continue;
            }
            let Some((source, selected)) = selections.next() else {
                return Err(foreign_identity(
                    id,
                    "Identity is missing a nested type selection",
                ));
            };
            if source.source_id != call.source_id
                || source.span.start < previous_end
                || source.span.start >= source.span.end
                || source.span.end > call.span.end
                || selected != symbol
            {
                return Err(foreign_identity(
                    id,
                    "Identity changed a nested type selection",
                ));
            }
            previous_end = source.span.end;
        }
        if selections.next().is_some() {
            return Err(foreign_identity(
                id,
                "Identity has an extra nested type selection",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use source_text::Span;
    use symbols::SymbolNameRef;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported};

    fn span(start: usize, end: usize) -> SourceSpan {
        SourceSpan {
            source_id: Default::default(),
            span: Span { start, end },
        }
    }

    #[test]
    fn check_identity_type_application_classifies_handoff_defects_and_unsupported_nested_types() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut top = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::Data, SymbolNameRef::Static("Box")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                    (SymbolKind::Data, SymbolNameRef::Static("Item")),
                ],
            )
            .handles();
        let box_sym = top.next().unwrap();
        let tp_sym = top.next().unwrap();
        let item_sym = top.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let data_params =
            typed
                .data_type_parameters
                .insert_many([crate::source_state::data::TypeParameter {
                    symbol: tp_sym,
                    kind: TypeParameterKind::Type,
                    ..Default::default()
                }]);
        typed.push_data_definition(crate::source_state::data::DataDefinition {
            symbol: box_sym,
            type_parameters: data_params,
            ..Default::default()
        });

        let item_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: item_sym,
            name: Default::default(),
        });
        let tp_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: tp_sym,
            name: Default::default(),
        });
        let slice_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: item_ref,
        });
        let generic_of = |typed: &mut TypedTrees, arg: TypeReferenceHandle| {
            let args = typed
                .type_reference_table
                .insert_type_reference_handles([arg]);
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: box_sym,
                    base_name: Default::default(),
                    lifetime_arguments: Default::default(),
                    arguments: args,
                })
        };
        let box_item = generic_of(&mut typed, item_ref);
        let box_tp = generic_of(&mut typed, tp_ref);
        let box_slice = generic_of(&mut typed, slice_ref);
        let box_stale = generic_of(&mut typed, TypeReferenceHandle::invalid());

        let id = MachineId::new(1).unwrap();
        let program = Program::new(&typed, false);
        let call_span = span(0, 30);
        let head_span = span(10, 14);

        // Positive: Box<Item> with matching nested selection succeeds.
        program
            .check_identity_type_application(
                id,
                box_item,
                &[],
                call_span,
                head_span,
                vec![(span(15, 19), item_sym)],
            )
            .expect("matching nested type selection succeeds");

        // Missing or extra nested selection -> ForeignIdentity.
        assert_eq!(
            program
                .check_identity_type_application(id, box_item, &[], call_span, head_span, vec![])
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .check_identity_type_application(
                    id,
                    box_item,
                    &[],
                    call_span,
                    head_span,
                    vec![(span(15, 19), item_sym), (span(20, 24), item_sym)],
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Type parameter outside scope -> ForeignIdentity.
        assert_eq!(
            program
                .check_identity_type_application(id, box_tp, &[], call_span, head_span, vec![])
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Stale nested TypeReferenceHandle -> ForeignIdentity.
        assert_eq!(
            program
                .check_identity_type_application(id, box_stale, &[], call_span, head_span, vec![])
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Non-nominal nested type argument (Slice) -> retained Unsupported.
        assert_eq!(
            program
                .check_identity_type_application(id, box_slice, &[], call_span, head_span, vec![])
                .unwrap_err()
                .reason,
            Unsupported
        );
    }
}
