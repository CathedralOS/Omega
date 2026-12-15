use super::*;

/// One arm of an unfolded clause operand: the premises under which the
/// arm is taken, and its value table with the operand's root in it.
pub(in crate::read) type OperandArm =
    (Vec<Proposition>, Vec<semantic_vocabulary::ClauseValue>, u32);

impl Program<'_> {
    /// Bind the fixed declaration, written type, and both subjects before
    /// selecting the corresponding identity in the proof vocabulary.
    pub(in crate::read) fn identity_inputs(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        call: &TableCallExpression,
    ) -> Checked<(SymbolHandle, [ExpressionHandle; 2], SourceOrigin)> {
        use crate::declaration_selection::AuthoredDeclarationSelectionKind::{
            Call, StaticArgument,
        };

        let foreign = |what| foreign_identity(id, what);
        let typed = self.typed;
        let expressions = &typed.expression_table;
        let source = expressions.source_span(expression);
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
        {
            return Err(reject(
                id,
                SourceOrigin::of(source),
                "Identity cannot use a receiver, evidence arguments, or operational acknowledgements",
            ));
        }
        if call.runtime_call.is_some()
            || call.build_selection.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.requirement_application.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(foreign("Identity has a special invocation form"));
        }
        let [argument] = call.machine_arguments.as_ref() else {
            return Err(reject(
                id,
                SourceOrigin::of(source),
                "Identity requires one explicit type argument",
            ));
        };
        if !typed.contains_type_reference(argument.type_reference) {
            return Err(foreign("Identity lost its written type reference"));
        }
        let (subject, applied) = match typed
            .type_reference_table
            .type_reference(argument.type_reference)
        {
            TypeReferenceNode::Named { symbol, .. }
                if !argument.path.is_empty() && *symbol == argument.symbol =>
            {
                (*symbol, false)
            }
            TypeReferenceNode::Generic { base_symbol, .. }
                if argument.path.is_empty() && !argument.symbol.is_valid() =>
            {
                (*base_symbol, true)
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                return Err(foreign("Identity lost its exact written type"));
            }
            _ => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("Identity over a non-nominal type argument"),
                ));
            }
        };
        if !typed.symbols.symbols().nodes().is_valid(subject)
            || argument.application.is_some()
            || argument.const_literal.is_some()
            || argument.evidence_projection.is_some()
            || argument.authored_machine_application.is_valid()
            || argument.authored_selection.is_some()
        {
            return Err(foreign("Identity lost its exact written type"));
        }
        let application_handle = call.authored_machine_application;
        if !expressions.static_machine_application_is_valid(application_handle) {
            return Err(foreign("Identity lost its authored type application"));
        }
        let application = expressions.static_machine_application(application_handle);
        // A concrete body's result belongs to its entry state, while its
        // static applications belong to the machine. A bodyless requirement
        // owns its own result and its written applications directly.
        let owner = self.contract_operator_owner(id, scope)?;
        let owner = self.entered_machine(owner).unwrap_or(owner);
        // An Identity in a named proposition's formula was written there.
        let owner = self
            .applied_propositions
            .iter()
            .rev()
            .find_map(|applied| applied.declaration)
            .unwrap_or(owner);
        if !typed.symbols.symbols().nodes().is_valid(owner) || application.lexical_owner != owner {
            return Err(foreign(
                "Identity application has a different lexical declaration",
            ));
        }
        if application.registration_operation != call.target_symbol
            || application.callable_contract_source.is_valid()
            || application.source_record_receiver.is_some()
            || application.lifetime_binding_declaration.is_valid()
            || application.binding_declaration.is_valid()
            || application.conformance_selection.is_some()
            || !application.input_selections.is_empty()
            || !application.selected_machine_arguments.is_empty()
            || !application.bindings.is_empty()
            || !application.lifetime_bindings.is_empty()
            || !matches!(
                expressions.static_machine_application_arguments(application_handle),
                [applied] if applied == argument || {
                    // A proposition generated at closed types copies the
                    // call's argument and its application's apart: the same
                    // written type in two rows.
                    let retained = applied.type_reference;
                    if !typed.contains_type_reference(retained) {
                        false
                    } else {
                        let mut applied = applied.clone();
                        applied.type_reference = argument.type_reference;
                        applied == *argument
                            && (typed.type_reference_table.type_reference(retained)
                                == typed
                                    .type_reference_table
                                    .type_reference(argument.type_reference)
                                || matches!(
                                    typed.type_reference_table.type_reference(retained),
                                    TypeReferenceNode::Generic { .. }
                                ) && typed.normalized_type_identity(retained)
                                    == typed.normalized_type_identity(argument.type_reference))
                    }
                }
            )
        {
            return Err(foreign("Identity changed its authored type application"));
        }
        let within_call = |selected: source_text::SourceSpan| {
            selected.source_id == source.source_id
                && source.span.start <= selected.span.start
                && selected.span.start < selected.span.end
                && selected.span.end <= source.span.end
        };
        let ledger = typed.authored_declaration_selections();
        let selection = call
            .authored_call_selection
            .ok_or_else(|| foreign("Identity lost its authored declaration"))?;
        let call_row = ledger
            .get(selection)
            .filter(|row| row.kind() == Call && within_call(row.source_span()))
            .ok_or_else(|| foreign("Identity changed its source call occurrence"))?;
        if call_row
            .target()
            .as_resolved()
            .map(|row| row.selected_symbol())
            != Some(call.target_symbol)
            || call.authored_call_binding.is_none()
        {
            return Err(foreign("Identity changed its selected declaration"));
        }
        let call_source = call_row.source_span();
        self.direct_selection(
            id,
            call.target_symbol,
            Some(selection),
            call.authored_call_binding,
        )?;

        let mut attached_call = false;
        let mut written_type = None;
        let mut nested_types = Vec::new();
        for occurrence in expressions.authored_selection_occurrences(expression) {
            let row = ledger
                .get(occurrence)
                .ok_or_else(|| foreign("Identity lost an attached source selection"))?;
            if occurrence == selection {
                if std::mem::replace(&mut attached_call, true) {
                    return Err(foreign("Identity repeats its source call occurrence"));
                }
            } else if row.kind() == StaticArgument
                && row.top_level_static_argument_position() == Some(0)
                && written_type.replace(row).is_some()
            {
                return Err(foreign("Identity repeats its written type selection"));
            } else if applied
                && row.kind() == StaticArgument
                && row.top_level_static_argument_position().is_none()
            {
                let symbol = row
                    .target()
                    .as_resolved()
                    .map(|selected| selected.selected_symbol())
                    .ok_or_else(|| foreign("Identity has an unresolved nested type selection"))?;
                nested_types.push((row.source_span(), symbol));
            }
        }
        // Name resolution records selections for declarations. A lexical type
        // parameter instead has its identity in the current type telescope.
        let parameter_in_scope = typed.symbols.get(subject).kind
            == symbols::SymbolKind::TypeParameter
            && self.scope.iter().any(|(binder, _)| *binder == subject);
        // A requirement written over a binder has a prepared copy that names
        // the supplied type. The binder is the one the same retained call
        // occurrence writes in the requirement's own signature.
        let template_binder =
            |declaration: &crate::source_state::trait_definition::TraitDefinition,
             template: SymbolHandle,
             copied: bool| {
                let original = typed.trait_machine_signature_by_symbol(declaration, template)?;
                let contracts = typed.signature_contracts.span(original.contracts)?;
                let mut pending = Vec::new();
                for contract in contracts {
                    pending.extend(
                        typed
                            .proof_facts
                            .span(contract.facts)?
                            .iter()
                            .filter_map(|fact| fact.as_expression().copied()),
                    );
                }
                while let Some(handle) = pending.pop() {
                    // An absent optional child has no expression to search.
                    if !expressions.expression_is_valid(handle) {
                        continue;
                    }
                    let node = expressions.expression(handle);
                    // A copy's call keeps the requirement's source
                    // occurrence but records its own selection row.
                    let same_occurrence = |written: Option<_>| {
                        written == Some(selection)
                            || copied
                                && written.and_then(|written| ledger.get(written)).is_some_and(
                                    |row| row.kind() == Call && row.source_span() == call_source,
                                )
                    };
                    if let ExpressionNode::Call(written) = node
                        && same_occurrence(written.authored_call_selection)
                        && written.target_symbol == call.target_symbol
                        && let [binder] = written.machine_arguments.as_ref()
                        && typed.symbols.symbols().nodes().is_valid(binder.symbol)
                        && typed.symbols.get(binder.symbol).kind
                            == symbols::SymbolKind::TypeParameter
                    {
                        return Some(binder.symbol);
                    }
                    typed.expression_children(node, |child| pending.push(child));
                }
                None
            };
        let written_binder =
            |declaration: &crate::source_state::trait_definition::TraitDefinition| {
                template_binder(
                    declaration,
                    typed
                        .closed_requirement_application(owner)
                        .map_or(owner, |closed| closed.template),
                    false,
                )
            };
        let names_subject = |supplied: crate::source_state::types::TypeReferenceHandle| {
            typed.contains_type_reference(supplied)
                && matches!(typed.type_reference_table.type_reference(supplied),
                    TypeReferenceNode::Named { symbol, .. } if *symbol == subject)
        };
        let supplied_type = if written_type.is_none()
            && !parameter_in_scope
            && let Some(supplier) = self.clause_supplier
        {
            let lexical = typed.symbols.get(supplier).parent;
            let required = typed
                .static_record_bound_requirement(lexical, supplier, owner)
                .map_err(|_| foreign("Identity lost its supplying requirement scope"))?;
            required.is_some_and(|required| {
                written_binder(required.application.declaration).is_some_and(|binder| {
                    names_subject(required.application.parameter_argument(typed, binder))
                })
            })
        } else if written_type.is_none()
            && !parameter_in_scope
            && let Some(conformance) = self.witness_conformance
            && let Some(conformance) = typed.conformance_by_symbol(conformance)
        {
            let declaring = typed
                .closed_requirement_application(owner)
                .map_or(typed.symbols.get(owner).parent, |closed| {
                    closed.declaring_trait
                });
            // A requirement's clause read for a member of an implementation:
            // `Identity::<T>` in `EqualImpliesIdentity<T>` is `Identity::<N>`
            // for `NByV satisfies EqualImpliesIdentity<N>`.
            typed
                .trait_definition_by_symbol(declaring)
                .and_then(written_binder)
                .is_some_and(|binder| {
                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                        typed,
                        conformance,
                    )
                    .and_then(|root| root.declaring_scope(typed, declaring))
                    .is_some_and(|scope| names_subject(scope.parameter_argument(typed, binder)))
                })
        } else {
            false
        };
        let specialized_type =
            if (applied || written_type.is_none()) && !parameter_in_scope && !supplied_type {
                self.specialized_identity_type(id, owner, call, argument.type_reference, applied)?
            } else {
                None
            };
        // A member the compiler copied from its trait's requirement, such as
        // a synthesized equality evidence law, writes the implementation's
        // type where the requirement wrote `Identity::<T>` with the same call
        // occurrence.
        let copied_requirement = !parameter_in_scope
            && !supplied_type
            && specialized_type.is_none()
            && written_type.is_none_or(|row| {
                let typed_source = row.source_span();
                !within_call(typed_source) || typed_source.span.start < call_source.span.end
            })
            && [owner, typed.symbols.get(owner).parent]
                .into_iter()
                .filter_map(|member| typed.owned_conformance_realization(member))
                .any(|(conformance, row)| {
                    matches!(
                        row.source,
                        crate::source_state::trait_definition::ConformanceRowSource::TraitDefault
                            | crate::source_state::trait_definition::ConformanceRowSource::Synthesized
                    ) && typed
                        .trait_definition_by_symbol(row.declaring_trait)
                        .and_then(|declaration| template_binder(declaration, row.requirement, true))
                        .is_some_and(|binder| {
                            crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                                typed,
                                conformance,
                            )
                            .and_then(|root| root.declaring_scope(typed, row.declaring_trait))
                            .is_some_and(|scope| {
                                names_subject(scope.parameter_argument(typed, binder))
                            })
                        })
                });
        // A machine that satisfies a requirement directly reads the closed
        // copy of the requirement, whose clause keeps the requirement's call
        // over the trait's binder: the copy's trait application supplies
        // that binder's type.
        let realized_requirement = written_type.is_none()
            && !parameter_in_scope
            && !supplied_type
            && specialized_type.is_none()
            && !copied_requirement
            && typed
                .closed_requirement_application(owner)
                .is_some_and(|closed| {
                    typed
                        .trait_definition_by_symbol(closed.declaring_trait)
                        .and_then(|declaration| template_binder(declaration, closed.template, true))
                        .is_some_and(|binder| {
                            closed
                                .trait_scope
                                .scope(typed)
                                .and_then(|root| {
                                    root.declaring_scope(typed, closed.declaring_trait)
                                })
                                .is_some_and(|scope| {
                                    names_subject(scope.parameter_argument(typed, binder))
                                })
                        })
                });
        if !attached_call
            || written_type.map_or(
                !(parameter_in_scope
                    || supplied_type
                    || specialized_type.is_some()
                    || copied_requirement
                    || realized_requirement),
                |row| {
                    let typed_source = row.source_span();
                    // A copied requirement's type is the implementation's
                    // argument, written at the implementation's header.
                    !copied_requirement
                        && (!within_call(typed_source)
                            || typed_source.span.start < call_source.span.end)
                        || row
                            .target()
                            .as_resolved()
                            .map(|selected| selected.selected_symbol())
                            != Some(subject)
                },
            )
        {
            return Err(foreign(
                "Identity lost the source selection for its written type",
            ));
        }

        // A declaration can write just its type parameter at this occurrence.
        // Its supplied type may have nested arguments written elsewhere.
        let supplied_for_binder = specialized_type.as_ref().is_some_and(|(authored, bindings)| {
            matches!(typed.type_reference_table.type_reference(*authored),
                TypeReferenceNode::Named { symbol, .. } if bindings.iter().any(|binding| binding.parameter == *symbol))
        });
        if applied && supplied_for_binder {
            if written_type.is_some() || !nested_types.is_empty() {
                return Err(foreign(
                    "Identity has an extra selection for a substituted type parameter",
                ));
            }
        } else if applied {
            let head =
                written_type.ok_or_else(|| foreign("Identity lost its applied type selection"))?;
            let (written, bindings) = specialized_type
                .as_ref()
                .map(|(authored, bindings)| (*authored, bindings.as_slice()))
                .unwrap_or((argument.type_reference, &[]));
            self.check_identity_type_application(
                id,
                written,
                bindings,
                source,
                head.source_span(),
                nested_types,
            )?;
        }

        let [left, right] = expressions.expression_handles(call.arguments) else {
            return Err(reject(
                id,
                SourceOrigin::Authored(call_source),
                "Identity requires two subjects",
            ));
        };
        Ok((
            subject,
            [*left, *right],
            SourceOrigin::Authored(call_source),
        ))
    }

    pub(in crate::read) fn identity_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        call: &TableCallExpression,
    ) -> Checked<Proposition> {
        let (subject_type, [left, right], origin) =
            self.identity_inputs(id, scope, expression, call)?;
        let written = call.machine_arguments[0].type_reference;
        self.identity_over(id, scope, subject_type, written, [left, right], origin)
    }

    /// A transparent mathematical wrapper whose body is exactly
    /// `|proof|::Identity::<A>(left, right)` over its type binder `A` and two
    /// of its formals, such as `same_result::<T>(a, b)`: the Identity at the
    /// type the call writes for `A`, over the call's arguments for those
    /// formals. Any other definition is not a wrapper.
    pub(in crate::read) fn wrapped_identity(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        call: &TableCallExpression,
    ) -> Checked<Option<Proposition>> {
        use crate::source_state::mathematical::MathematicalBody;
        let typed = self.typed;
        let Some((_, definition)) = self.mathematical_definition(call.target_symbol) else {
            return Ok(None);
        };
        let MathematicalBody::Definition(body) = definition.body else {
            return Ok(None);
        };
        let Some(inner) = typed.expression_table.call_node(body) else {
            return Ok(None);
        };
        if typed
            .symbols
            .fixed_core_declaration_for_symbol(inner.target_symbol)
            != Some(symbols::FixedCoreDeclaration::Identity)
        {
            return Ok(None);
        }
        let [written] = inner.machine_arguments.as_ref() else {
            return Ok(None);
        };
        let [inner_left, inner_right] = typed.expression_table.expression_handles(inner.arguments)
        else {
            return Ok(None);
        };
        // The body names its binder by symbol; a written type names it
        // through a named reference.
        let binder = if typed.contains_type_reference(written.type_reference) {
            match typed
                .type_reference_table
                .type_reference(written.type_reference)
            {
                TypeReferenceNode::Named { symbol, .. } => *symbol,
                _ => return Ok(None),
            }
        } else {
            written.symbol
        };
        let declared = typed.data_type_parameters.span_or_empty(definition.binders);
        let Some(position) = declared.iter().position(|known| known.symbol == binder) else {
            return Ok(None);
        };
        let formals = typed.mathematical_parameters(definition.parameters);
        let formal = |side: ExpressionHandle| match typed.expression_table.expression(side) {
            ExpressionNode::Name(path) => formals
                .iter()
                .position(|formal| formal.symbol == path.symbol),
            _ => None,
        };
        let (Some(left_formal), Some(right_formal)) = (formal(*inner_left), formal(*inner_right))
        else {
            return Ok(None);
        };
        // From here the call is a wrapper application, and every part of it
        // must be exact.
        self.served(id, definition.symbol)?;
        let origin = SourceOrigin::of(typed.expression_table.source_span(expression));
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
        {
            return Err(reject(
                id,
                origin,
                "Identity wrapper cannot use a receiver, evidence arguments, or operational acknowledgements",
            ));
        }
        if call.runtime_call.is_some()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.build_selection.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(foreign_identity(
                id,
                "Identity wrapper has a special invocation form",
            ));
        }
        let binders = self.definition_binders(id, definition)?;
        if !matches!(
            binders.get(position),
            Some(crate::read::clauses::mathematics::DefinitionBinder::Type(_))
        ) {
            return Err(reject(
                id,
                origin,
                "Identity wrapper over a binder that is not a type",
            ));
        }
        // Leading level binders may be elided; every other binder is written.
        let elided = binders
            .len()
            .checked_sub(call.machine_arguments.len())
            .filter(|&missing| {
                binders.iter().take(missing).all(|binder| {
                    matches!(
                        binder,
                        crate::read::clauses::mathematics::DefinitionBinder::Level(_)
                    )
                })
            })
            .ok_or_else(|| {
                reject(
                    id,
                    origin,
                    "Identity wrapper without an argument for each binder",
                )
            })?;
        let argument = &call.machine_arguments[position
            .checked_sub(elided)
            .expect("type binder is not among elided level binders")];
        if argument.const_literal.is_some() || argument.evidence_projection.is_some() {
            return Err(reject(
                id,
                origin,
                "Identity wrapper requires a type argument for its type binder",
            ));
        }
        if !typed.contains_type_reference(argument.type_reference) {
            return Err(foreign_identity(
                id,
                "Identity wrapper lost its written type",
            ));
        }
        let subject = match typed
            .type_reference_table
            .type_reference(argument.type_reference)
        {
            TypeReferenceNode::Named { symbol, .. } => *symbol,
            TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
            _ => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("Identity wrapper over a non-nominal type argument"),
                ));
            }
        };
        if !typed.symbols.symbols().nodes().is_valid(subject) {
            return Err(foreign_identity(
                id,
                "Identity wrapper lost its written type",
            ));
        }
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        let arguments = typed.expression_table.expression_handles(call.arguments);
        if arguments.len() != formals.len() {
            return Err(reject(
                id,
                origin,
                "Identity wrapper argument correspondence",
            ));
        }
        let origin = SourceOrigin::Authored(typed.expression_table.source_span(expression));
        self.identity_over(
            id,
            scope,
            subject,
            argument.type_reference,
            [arguments[left_formal], arguments[right_formal]],
            origin,
        )
        .map(Some)
    }

    /// The Identity of `left` and `right` at the written type `written`,
    /// whose declaration is `subject_type`.
    fn identity_over(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        subject_type: SymbolHandle,
        written: crate::source_state::types::TypeReferenceHandle,
        [left, right]: [ExpressionHandle; 2],
        origin: SourceOrigin,
    ) -> Checked<Proposition> {
        if self.typed.core_vocabulary(subject_type)
            == Some(language_core::core_vocabulary::CoreVocabulary::FloatMeaning)
        {
            return self.float_meaning_identity(id, scope, left, right);
        }
        if !self.mathematical
            && self.typed.core_vocabulary(subject_type)
                == Some(language_core::core_vocabulary::CoreVocabulary::ProofNatural)
        {
            let left = self
                .clause_term(id, scope, left, ClauseUse::Natural)?
                .integer(id)?;
            let right = self
                .clause_term(id, scope, right, ClauseUse::Natural)?
                .integer(id)?;
            return mathematical_relation(BinaryOperator::Equal, left, right, id);
        }
        // The mathematical signature owns recursive data and records containing it.
        // A runtime contract can state an Identity over that data, but its terms
        // need a mathematical interpretation before the checker can judge them.
        if !self.mathematical
            && self
                .data_declaration(subject_type)
                .is_some_and(|data| self.is_mathematical_data(data))
        {
            return Err(refuse_at(
                id,
                Unserved::Contract("Identity over proof-only data in an executable contract"),
            )
            .with_source_span(origin.span()));
        }
        let carrier = self.value_type(id, written)?;
        if !self.mathematical {
            let left_arms = self.unfolded_operand_arms(id, scope, left, Some(carrier))?;
            let right_arms = self.unfolded_operand_arms(id, scope, right, Some(carrier))?;
            if left_arms.is_some() || right_arms.is_some() {
                let mut sides = Vec::with_capacity(2);
                for (arms, expression) in [(left_arms, left), (right_arms, right)] {
                    sides.push(match arms {
                        Some((_, arms)) => arms,
                        None => {
                            let mut values = Vec::new();
                            let root = self
                                .clause_term(
                                    id,
                                    scope,
                                    expression,
                                    ClauseUse::Operand(carrier, &mut values),
                                )?
                                .operand(id)?;
                            vec![(Vec::new(), values, root)]
                        }
                    });
                }
                return self.identity_of_arms(id, &sides[0], &sides[1]);
            }
        }
        let (left_expression, right_expression) = (left, right);
        let mut values = Vec::new();
        let left = self
            .clause_term(id, scope, left, ClauseUse::Operand(carrier, &mut values))?
            .operand(id)?;
        let right = self
            .clause_term(id, scope, right, ClauseUse::Operand(carrier, &mut values))?
            .operand(id)?;
        if !self.mathematical
            && let Some(relation) = self
                .executable_quotient_of(carrier)
                .map(|quotient| quotient.relation)
        {
            let classes = semantic_vocabulary::ClauseIdentity {
                values,
                left,
                right,
            };
            self.quotient_soundness(
                id,
                scope,
                relation,
                [left_expression, right_expression],
                &classes,
            )
            .map_err(|refusal| refusal.with_source_span(origin.span()))?;
            return Ok(Proposition::DeclarationIdentity(classes));
        }
        // The receiver needs the original carrier and operands when it checks
        // the proof that connects this identity to a builtin comparison.
        if !self.mathematical {
            return self.field_identities(id, values, left, right);
        }
        Ok(Proposition::DeclarationIdentity(
            semantic_vocabulary::ClauseIdentity {
                values,
                left,
                right,
            },
        ))
    }

    /// An Identity whose sides unfolded into arms: for each pair of arms,
    /// both arms' premises and the Identity of their values. One arm on
    /// each side with no premise is that Identity alone.
    fn identity_of_arms(
        &self,
        id: MachineId,
        left: &[OperandArm],
        right: &[OperandArm],
    ) -> Checked<Proposition> {
        let mut alternatives = Vec::with_capacity(left.len() * right.len());
        for (left_premises, left_values, left_root) in left {
            for (right_premises, right_values, right_root) in right {
                let offset = u32::try_from(left_values.len())
                    .map_err(|_| foreign_identity(id, "clause term table overflow"))?;
                let mut values = left_values.clone();
                values.extend(right_values.iter().cloned().map(|mut value| {
                    if let semantic_vocabulary::ClauseOperand::Application { arguments, .. }
                    | semantic_vocabulary::ClauseOperand::MathematicalApplication {
                        arguments,
                        ..
                    }
                    | semantic_vocabulary::ClauseOperand::Construction { arguments, .. } =
                        &mut value.operand
                    {
                        for argument in arguments {
                            *argument += offset;
                        }
                    }
                    value
                }));
                let identity =
                    self.field_identities(id, values, *left_root, right_root + offset)?;
                let mut parts = left_premises.clone();
                parts.extend(right_premises.iter().cloned());
                parts.push(identity);
                alternatives.push(match parts.len() {
                    1 => parts.pop().expect("one part"),
                    _ => crate::canonical::conjunction(parts, id)?,
                });
            }
        }
        match alternatives.len() {
            1 => Ok(alternatives.pop().expect("one alternative")),
            _ => crate::canonical::disjunction(alternatives, id),
        }
    }

    /// A clause operand that calls a closed implementation's member a
    /// requirement vouches for (`WriteFirst::try_from(value)` for a
    /// `reaches none` requirement) is the value its body computes
    /// (contracts.md, "admitted computation"; domains.md, "Eligible total,
    /// pure machine calls may occur as denotational value terms inside
    /// propositions"). A body that is one expression is one arm; an
    /// exhaustive Boolean transition is one arm per branch, each under its
    /// branch premise. The values name the caller's places. `None` when the
    /// operand is no such call, or its result is a scalar, which the
    /// ordinary operand reader already computes.
    pub(in crate::read) fn unfolded_operand_arms(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        carrier: Option<ValueType>,
    ) -> Checked<Option<(ValueType, Vec<OperandArm>)>> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        if self.mathematical
            || self.denoting_application
            || carrier.is_some_and(|carrier| carrier.scalar().is_some())
        {
            return Ok(None);
        }
        let table = &self.typed.expression_table;
        let ExpressionNode::Call(call) = table.expression(expression) else {
            return Ok(None);
        };
        let call = call.clone();
        let Some(member) = self.vouched_operand_member(id, &call)? else {
            return Ok(None);
        };
        let source = table.source_span(expression);
        let arguments = table.expression_handles(call.arguments).to_vec();
        let unfolded = self.unfold_machine(id, scope, source, &arguments, &call, member)?;
        if unfolded.result.scalar().is_some() {
            return Ok(None);
        }
        let read = self.within_clause_call(
            id,
            source,
            unfolded,
            true,
            |program, callee, body, expected, places| {
                if carrier.is_some_and(|carrier| carrier != expected) {
                    return Err(reject(
                        id,
                        SourceOrigin::of(source),
                        "unfolded call's result differs from its written carrier",
                    ));
                }
                let read_operand_arm =
                    |program: &mut Self,
                     arm_scope: &ClauseScope<'_>,
                     value: crate::source_state::expression::ExpressionHandle,
                     premise: Option<semantic_vocabulary::Proposition>|
                     -> Checked<_> {
                        let mut values = Vec::new();
                        let root = program
                            .clause_term(
                                id,
                                arm_scope,
                                value,
                                ClauseUse::Operand(expected, &mut values),
                            )?
                            .operand(id)?;
                        // The callee's formals name the caller's places.
                        let Proposition::DeclarationIdentity(rebound) =
                            &Self::rebind_clause_proposition(
                                id,
                                &Proposition::DeclarationIdentity(
                                    semantic_vocabulary::ClauseIdentity {
                                        values,
                                        left: root,
                                        right: root,
                                    },
                                ),
                                places,
                            )?
                        else {
                            unreachable!("DeclarationIdentity rebinds to DeclarationIdentity");
                        };
                        let premises = premise
                            .map(|premise| Self::rebind_clause_proposition(id, &premise, places))
                            .transpose()?
                            .into_iter()
                            .collect();
                        Ok((premises, rebound.values.clone(), root))
                    };
                let arms = match body {
                    Some(body) => vec![read_operand_arm(program, callee, body, None)?],
                    None => program
                        .with_value_dispatch(id, callee, callee.owner, false, read_operand_arm)?
                        .ok_or_else(|| {
                            unserved("called value machine in a clause is not one expression")
                        })?,
                };
                Ok(((expected, arms), false))
            },
        )?;
        self.record_realized_definition(id, member)?;
        self.unfolded_operands += 1;
        Ok(Some(read))
    }

    /// The member an operand's call computes with: one its requirement
    /// vouches for, or one the call names explicitly through its closed
    /// implementation (`WriteFirst::try_from(value)`), whose own
    /// declaration is pure and total. A binder's copy names the binder,
    /// never the record it selects, so it keeps the requirement's contract.
    fn vouched_operand_member(
        &mut self,
        id: MachineId,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Option<SymbolHandle>> {
        if let Some(member) = self.realized_requirement_member(id, call)? {
            return Ok(Some(member));
        }
        let typed = self.typed;
        if !call.receiver.is_valid() || call.static_requirement_dispatch.is_some() {
            return Ok(None);
        }
        let Some(receiver) = typed
            .expression_table
            .name_path_node(call.receiver)
            .map(|name| name.symbol)
        else {
            return Ok(None);
        };
        let Some(conformance) = typed.conformance_by_symbol(receiver) else {
            return Ok(None);
        };
        let requirement = typed
            .closed_requirement_application(call.target_symbol)
            .map_or(call.target_symbol, |row| row.template);
        let Some(row) = conformance
            .rows
            .iter()
            .find(|row| row.requirement == requirement && row.source.owns_realization())
        else {
            return Ok(None);
        };
        let member = row.realization_machine;
        if row.source == crate::source_state::trait_definition::ConformanceRowSource::Synthesized
            || !conformance.type_parameters.is_empty()
            || !conformance.lifetime_parameters.is_empty()
            || !typed
                .machine_by_symbol(member)
                .is_some_and(|machine| machine.body_is_present)
        {
            return Ok(None);
        }
        let (declaration, state) = self.declaration(id, member)?;
        let crashes = typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
            .any(|contract| {
                matches!(
                    contract.kind,
                    crate::source_state::signature::SignatureContractKind::Crashes { .. }
                )
            });
        let reaches = crate::publication::reach::authored_source_ceiling(
            typed,
            id,
            declaration.symbol,
            declaration.service_reach_row,
        )?
        .is_none_or(|services| !services.is_empty());
        let terminates = declaration
            .termination_plan
            .interface
            .published()
            .is_none_or(|guarantee| guarantee.promises_termination());
        Ok(
            (!crashes && !reaches && terminates && !declaration.suspends && !declaration.blocks)
                .then_some(member),
        )
    }

    /// An Identity with a literal of data with storage on one side, as
    /// `Identity::<Pair>(value, Pair { first: value.first, last: value.last })`.
    /// A record whose identity is its fields is identical to a literal
    /// exactly when each field is identical to the literal's operand for it
    /// (contracts.md, "Record identity from field identities"); a value is
    /// identical to a case literal exactly when it is in that case and each
    /// payload field is identical to its operand. The Identity is stated as
    /// those parts whenever the other side is an input whose fields can be
    /// named, so a module publishes no construction. Any other pair stays
    /// one Identity for the lowered-form checker to judge.
    fn field_identities(
        &self,
        id: MachineId,
        mut values: Vec<semantic_vocabulary::ClauseValue>,
        left: u32,
        right: u32,
    ) -> Checked<Proposition> {
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment as Segment, ClauseCarrier, ClauseOperand, ClauseValue,
            ContentPlaceVersion, ScalarTerm, ScalarType, StructuralCaseSubject,
        };
        let mut pending = vec![(left, right)];
        let mut parts = Vec::new();
        let mut pairs = Vec::new();
        while let Some((left, right)) = pending.pop() {
            let operand = |position: u32| &values[position as usize].operand;
            let (built, other) = match (operand(left), operand(right)) {
                (ClauseOperand::Construction { .. }, _) => (left, right),
                (_, ClauseOperand::Construction { .. }) => (right, left),
                _ => {
                    pairs.push((left, right));
                    continue;
                }
            };
            let ClauseOperand::Construction { case, arguments } = operand(built).clone() else {
                unreachable!("the match found a construction");
            };
            match operand(other).clone() {
                ClauseOperand::Construction {
                    case: other_case,
                    arguments: other_arguments,
                } => {
                    if other_case != case {
                        parts.push(Proposition::Falsehood);
                    } else {
                        pending.extend(arguments.into_iter().zip(other_arguments));
                    }
                }
                ClauseOperand::Input(subject) => {
                    let ClauseCarrier::Structural(record) = values[built as usize].carrier else {
                        pairs.push((left, right));
                        continue;
                    };
                    let data = self.data_type(id, record)?;
                    let fields: Vec<_> = match case {
                        None => data.fields().iter().map(|field| field.id).collect(),
                        Some(case) => data
                            .cases()
                            .iter()
                            .find(|known| known.id == case)
                            .map(|known| known.fields.iter().map(|field| field.id).collect())
                            .ok_or_else(|| {
                                foreign_identity(id, "Identity case literal lost its case")
                            })?,
                    };
                    if fields.len() != arguments.len() {
                        return Err(foreign_identity(id, "Identity literal lost a field"));
                    }
                    let mut prefix = subject.path().to_vec();
                    if let Some(case) = case {
                        parts.push(Proposition::StructuralCaseMembership {
                            subject: subject.clone(),
                            case,
                        });
                        prefix.push(Segment::Case(case));
                    }
                    let mut named = Vec::with_capacity(fields.len());
                    for (field, &argument) in fields.into_iter().zip(&arguments) {
                        let mut path = prefix.clone();
                        path.push(Segment::Field(field));
                        let carrier = values[argument as usize].carrier;
                        let root = subject.root();
                        let operand = match carrier {
                            ClauseCarrier::Structural(_) => {
                                ClauseOperand::Input(StructuralCaseSubject::new(root, path))
                            }
                            ClauseCarrier::Scalar(ScalarType::Integer(scalar_type)) => {
                                ClauseOperand::Scalar(ScalarTerm::IntegerField {
                                    version: ContentPlaceVersion::Current,
                                    root,
                                    path,
                                    scalar_type,
                                })
                            }
                            ClauseCarrier::Scalar(ScalarType::Boolean) => {
                                ClauseOperand::Scalar(ScalarTerm::BooleanField {
                                    version: ContentPlaceVersion::Current,
                                    root,
                                    path,
                                })
                            }
                            _ => break,
                        };
                        named.push((operand, carrier, argument));
                    }
                    if named.len() != arguments.len() {
                        pairs.push((left, right));
                        continue;
                    }
                    for (operand, carrier, argument) in named {
                        let position = u32::try_from(values.len())
                            .map_err(|_| foreign_identity(id, "clause term table overflow"))?;
                        values.push(ClauseValue { carrier, operand });
                        pending.push((position, argument));
                    }
                }
                _ => pairs.push((left, right)),
            }
        }
        // Each part keeps only the values its two sides reach, renumbered in
        // their original order.
        for (left, right) in pairs.into_iter().rev() {
            let mut reached = vec![false; values.len()];
            let mut walk = vec![left, right];
            while let Some(position) = walk.pop() {
                if std::mem::replace(&mut reached[position as usize], true) {
                    continue;
                }
                if let ClauseOperand::Application { arguments, .. }
                | ClauseOperand::MathematicalApplication { arguments, .. }
                | ClauseOperand::Construction { arguments, .. } =
                    &values[position as usize].operand
                {
                    walk.extend(arguments);
                }
            }
            let mut renumbered = vec![0u32; values.len()];
            let mut kept = Vec::new();
            for (position, value) in values.iter().enumerate() {
                if !reached[position] {
                    continue;
                }
                renumbered[position] = u32::try_from(kept.len())
                    .map_err(|_| foreign_identity(id, "clause term table overflow"))?;
                let mut value = value.clone();
                if let ClauseOperand::Application { arguments, .. }
                | ClauseOperand::MathematicalApplication { arguments, .. }
                | ClauseOperand::Construction { arguments, .. } = &mut value.operand
                {
                    for argument in arguments {
                        *argument = renumbered[*argument as usize];
                    }
                }
                kept.push(value);
            }
            parts.push(Proposition::DeclarationIdentity(
                semantic_vocabulary::ClauseIdentity {
                    values: kept,
                    left: renumbered[left as usize],
                    right: renumbered[right as usize],
                },
            ));
        }
        match parts.len() {
            1 => Ok(parts.pop().expect("one part")),
            _ => crate::canonical::conjunction(parts, id),
        }
    }

    /// Records what proves an Identity of two classes of an executable
    /// quotient: the quotient's relation read at the two representatives,
    /// as one Identity. Only two classes written `value as Quotient` have
    /// representatives to relate; any other Identity of the quotient's
    /// values is left opaque, so nothing proves it but an equal premise.
    pub(super) fn quotient_soundness(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        relation: SymbolHandle,
        sides: [ExpressionHandle; 2],
        classes: &semantic_vocabulary::ClauseIdentity,
    ) -> Checked<()> {
        let typed = self.typed;
        let mut representatives = Vec::with_capacity(2);
        for side in sides {
            match typed.expression_table.expression(side) {
                ExpressionNode::Cast(cast) => representatives.push(cast.value),
                _ => return Ok(()),
            }
        }
        let (index, definition) = self.mathematical_definition(relation).ok_or_else(|| {
            foreign_identity(id, "quotient relation that is no mathematical definition")
        })?;
        let body = self.mathematical_predicate_definition(
            id,
            index,
            self.scope_address_context(scope),
            &[],
        )?;
        let parameters = typed.mathematical_parameters(definition.parameters);
        if parameters.len() != 2 {
            return Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "quotient relation over something other than two values of its carrier",
            ));
        }
        self.applied_propositions.push(AppliedProposition {
            declaration: Some(definition.symbol),
            argument_owner: None,
            arguments: parameters
                .iter()
                .zip(&representatives)
                .map(|(parameter, &argument)| (parameter.symbol, argument))
                .collect(),
        });
        let read = self.definition_body(id, scope, definition, body);
        self.applied_propositions.pop();
        // The relation is one Identity, or one equality of two scalars,
        // which is their Identity at the scalar's type.
        let terminal_psi::MathematicalPredicateBody::Proposition(mut read) = read? else {
            return Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "quotient relation with an open type result",
            ));
        };
        let related = match &mut read {
            Proposition::DeclarationIdentity(related) => std::mem::replace(
                related,
                semantic_vocabulary::ClauseIdentity {
                    values: Vec::new(),
                    left: 0,
                    right: 0,
                },
            ),
            Proposition::Equal(left, right) if left.scalar_type() == right.scalar_type() => {
                let carrier = semantic_vocabulary::ClauseCarrier::Scalar(left.scalar_type());
                let left = std::mem::replace(left, ScalarTerm::Boolean(false));
                let right = std::mem::replace(right, ScalarTerm::Boolean(false));
                semantic_vocabulary::ClauseIdentity {
                    values: vec![
                        semantic_vocabulary::ClauseValue {
                            carrier,
                            operand: semantic_vocabulary::ClauseOperand::Scalar(left),
                        },
                        semantic_vocabulary::ClauseValue {
                            carrier,
                            operand: semantic_vocabulary::ClauseOperand::Scalar(right),
                        },
                    ],
                    left: 0,
                    right: 1,
                }
            }
            _ => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract(
                        "Identity of two classes of a quotient whose relation is not one Identity \
                         or one equality",
                    ),
                ));
            }
        };
        let row = terminal_check_tables::QuotientSoundness {
            classes: classes.clone(),
            related,
        };
        if !self
            .quotient_soundness
            .iter()
            .any(|(machine, known)| *machine == id && *known == row)
        {
            self.quotient_soundness.push((id, row));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::RecordType;
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{StaticMachineArgument, TableCastExpression};
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand, ClauseValue, StructuralCaseId};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    fn empty_scope() -> ClauseScope<'static> {
        ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::from_arena_index(1),
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: None,
        }
    }

    #[test]
    fn identity_inputs_classifies_violations_foreign_identity_and_non_nominal_types() {
        let mut typed = TypedTrees::default();
        let recv_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: SymbolHandle::from_arena_index(2),
            name: Default::default(),
        });
        let slice_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u32_ref,
        });
        let call_expr = typed
            .expression_table
            .insert(ExpressionNode::Call(Box::default()));

        let id = MachineId::new(1).unwrap();
        let scope = empty_scope();
        let mut program = Program::new(&typed, false);

        // User-authored receiver -> Violation.
        let with_receiver = TableCallExpression {
            receiver: recv_expr,
            ..Default::default()
        };
        assert_eq!(
            program
                .identity_inputs(id, &scope, call_expr, &with_receiver)
                .unwrap_err()
                .reason,
            Violation
        );

        // Missing explicit type argument -> Violation.
        assert_eq!(
            program
                .identity_inputs(id, &scope, call_expr, &TableCallExpression::default())
                .unwrap_err()
                .reason,
            Violation
        );

        // Compiler-attached special binding -> ForeignIdentity.
        let with_build_sel = TableCallExpression {
            build_selection: arena::Handle::from_arena_index(1),
            ..Default::default()
        };
        assert_eq!(
            program
                .identity_inputs(id, &scope, call_expr, &with_build_sel)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Stale type_reference handle -> ForeignIdentity.
        let with_stale_ref = TableCallExpression {
            machine_arguments: vec![StaticMachineArgument {
                type_reference: TypeReferenceHandle::invalid(),
                ..Default::default()
            }]
            .into(),
            ..Default::default()
        };
        assert_eq!(
            program
                .identity_inputs(id, &scope, call_expr, &with_stale_ref)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Non-nominal type argument (Slice) -> retained Unsupported.
        let with_slice = TableCallExpression {
            machine_arguments: vec![StaticMachineArgument {
                type_reference: slice_ref,
                ..Default::default()
            }]
            .into(),
            ..Default::default()
        };
        assert_eq!(
            program
                .identity_inputs(id, &scope, call_expr, &with_slice)
                .unwrap_err()
                .reason,
            Unsupported
        );
    }

    #[test]
    fn field_identities_and_quotient_soundness_report_corrupt_internal_rows_as_foreign_identity() {
        let mut typed = TypedTrees::default();
        let cast_expr = typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value: ExpressionHandle::invalid(),
                target_type: TypeReferenceHandle::invalid(),
                operand_type: TypeReferenceHandle::invalid(),
                recast_storage_type: TypeReferenceHandle::invalid(),
                result_type: TypeReferenceHandle::invalid(),
                target_label: Default::default(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: Default::default(),
                semantic_domain_arguments: Default::default(),
                semantic_domain_symbol: SymbolHandle::invalid(),
                semantic_domain_id: Default::default(),
                form: Default::default(),
            }));
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let rec = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                cleanup: None,
                identity: String::from("Empty"),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        let values = vec![
            ClauseValue {
                carrier: ClauseCarrier::Structural(rec),
                operand: ClauseOperand::Construction {
                    case: Some(StructuralCaseId::new(7).unwrap()),
                    arguments: Vec::new(),
                },
            },
            ClauseValue {
                carrier: ClauseCarrier::Structural(rec),
                operand: ClauseOperand::Input(StructuralCaseSubject::new(
                    PlaceId::new(1).unwrap(),
                    Vec::new(),
                )),
            },
        ];
        assert_eq!(
            program
                .field_identities(id, values, 0, 1)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        let scope = empty_scope();
        let classes = semantic_vocabulary::ClauseIdentity {
            values: Vec::new(),
            left: 0,
            right: 0,
        };
        assert_eq!(
            program
                .quotient_soundness(
                    id,
                    &scope,
                    SymbolHandle::from_arena_index(99),
                    [cast_expr, cast_expr],
                    &classes,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }
}
