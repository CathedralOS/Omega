use super::*;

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

        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        if call.receiver.is_valid()
            || call.runtime_call.is_some()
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
            || !call.evidence_arguments.is_empty()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(unavailable("Identity has a special invocation form"));
        }
        let typed = self.typed;
        let expressions = &typed.expression_table;
        let [argument] = call.machine_arguments.as_ref() else {
            return Err(unavailable("Identity requires one explicit type argument"));
        };
        if !typed.contains_type_reference(argument.type_reference) {
            return Err(unavailable("Identity lost its written type reference"));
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
            _ => return Err(unavailable("Identity lost its exact written type")),
        };
        if !typed.symbols.symbols().nodes().is_valid(subject)
            || argument.application.is_some()
            || argument.const_literal.is_some()
            || argument.evidence_projection.is_some()
            || argument.authored_machine_application.is_valid()
            || argument.authored_selection.is_some()
        {
            return Err(unavailable("Identity lost its exact written type"));
        }
        let application_handle = call.authored_machine_application;
        if !expressions.static_machine_application_is_valid(application_handle) {
            return Err(unavailable("Identity lost its authored type application"));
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
            return Err(unavailable(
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
                    let mut applied = applied.clone();
                    applied.type_reference = argument.type_reference;
                    applied == *argument
                        && typed.contains_type_reference(retained)
                        && (typed.type_reference_table.type_reference(retained)
                            == typed.type_reference_table.type_reference(argument.type_reference)
                            || matches!(typed.type_reference_table.type_reference(retained), TypeReferenceNode::Generic {..})
                                && typed.normalized_type_identity(retained) == typed.normalized_type_identity(argument.type_reference))
                }
            )
        {
            return Err(unavailable(
                "Identity changed its authored type application",
            ));
        }
        let source = expressions.source_span(expression);
        let within_call = |selected: source_text::SourceSpan| {
            selected.source_id == source.source_id
                && source.span.start <= selected.span.start
                && selected.span.start < selected.span.end
                && selected.span.end <= source.span.end
        };
        let ledger = typed.authored_declaration_selections();
        let selection = call
            .authored_call_selection
            .ok_or_else(|| unavailable("Identity lost its authored declaration"))?;
        let call_row = ledger
            .get(selection)
            .filter(|row| row.kind() == Call && within_call(row.source_span()))
            .ok_or_else(|| unavailable("Identity changed its source call occurrence"))?;
        if call_row
            .target()
            .as_resolved()
            .map(|row| row.selected_symbol())
            != Some(call.target_symbol)
            || call.authored_call_binding.is_none()
        {
            return Err(unavailable("Identity changed its selected declaration"));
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
                .ok_or_else(|| unavailable("Identity lost an attached source selection"))?;
            if occurrence == selection {
                if std::mem::replace(&mut attached_call, true) {
                    return Err(unavailable("Identity repeats its source call occurrence"));
                }
            } else if row.kind() == StaticArgument
                && row.top_level_static_argument_position() == Some(0)
                && written_type.replace(row).is_some()
            {
                return Err(unavailable("Identity repeats its written type selection"));
            } else if applied
                && row.kind() == StaticArgument
                && row.top_level_static_argument_position().is_none()
            {
                let symbol = row
                    .target()
                    .as_resolved()
                    .map(|selected| selected.selected_symbol())
                    .ok_or_else(|| {
                        unavailable("Identity has an unresolved nested type selection")
                    })?;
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
                .map_err(|_| unavailable("Identity lost its supplying requirement scope"))?;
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
            return Err(unavailable(
                "Identity lost the source selection for its written type",
            ));
        }

        if applied {
            let head = written_type
                .ok_or_else(|| unavailable("Identity lost its applied type selection"))?;
            let (written, bindings) = specialized_type
                .as_ref()
                .map(|(authored, application)| {
                    (
                        *authored,
                        expressions.static_machine_application_bindings(*application),
                    )
                })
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
        if self.typed.core_vocabulary(subject_type)
            == Some(language_core::core_vocabulary::CoreVocabulary::FloatMeaning)
        {
            return self.float_meaning_identity(id, scope, left, right);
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
        let carrier = self.value_type(id, call.machine_arguments[0].type_reference)?;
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
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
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
                            .ok_or_else(|| unserved("Identity case literal lost its case"))?,
                    };
                    if fields.len() != arguments.len() {
                        return Err(unserved("Identity literal lost a field"));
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
                            .map_err(|_| unserved("clause term table overflow"))?;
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
                    .map_err(|_| unserved("clause term table overflow"))?;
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
        Ok(match parts.len() {
            1 => parts.pop().expect("one part"),
            _ => Proposition::Conjunction(parts),
        })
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
        use crate::source_state::proposition::{PropositionBody, PropositionFormula};
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let mut representatives = Vec::with_capacity(2);
        for side in sides {
            match typed.expression_table.expression(side) {
                ExpressionNode::Cast(cast) => representatives.push(cast.value),
                _ => return Ok(()),
            }
        }
        let definition = typed
            .proposition_definition_by_symbol(relation)
            .ok_or_else(|| unserved("quotient relation that is no declared proposition"))?;
        let PropositionBody::Transparent {
            proposition: PropositionFormula::BooleanExpression(formula),
        } = &definition.body
        else {
            return Err(unserved("quotient relation declared without a formula"));
        };
        let parameters = typed
            .state_parameters
            .span(definition.parameters)
            .ok_or_else(|| unserved("quotient relation lost its parameters"))?;
        if parameters.len() != 2 {
            return Err(unserved(
                "quotient relation over something other than two values of its carrier",
            ));
        }
        self.applied_propositions.push(AppliedProposition {
            declaration: Some(definition.symbol),
            arguments: parameters
                .iter()
                .zip(&representatives)
                .map(|(parameter, &argument)| (parameter.symbol, argument))
                .collect(),
        });
        let read = self.clause(id, scope, *formula);
        self.applied_propositions.pop();
        // The relation is one Identity, or one equality of two scalars,
        // which is their Identity at the scalar's type.
        let mut read = read?;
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
                return Err(unserved(
                    "Identity of two classes of a quotient whose relation is not one Identity \
                     or one equality",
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
