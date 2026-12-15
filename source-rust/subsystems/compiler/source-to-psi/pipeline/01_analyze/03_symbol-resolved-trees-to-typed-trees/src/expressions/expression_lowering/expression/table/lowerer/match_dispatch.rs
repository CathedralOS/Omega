use super::{Diagnostic, ExpressionTableLowerer, lower_name, resolved, typed};
use crate::tables::expression_table;
use arena::Handle;

impl ExpressionTableLowerer<'_, '_> {
    pub(crate) fn lower_match(
        &mut self,
        dispatch: resolved::expression::TableMatchExpression,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let outer_captures = self.match_captures.len();
        let lowered = (|| {
            let source_captures = self.source.match_captures(dispatch);
            let mut captures = Vec::with_capacity(source_captures.len());
            for &authored in source_captures {
                let subject = self.source.match_subject(authored).subject;
                let value = self.lower_value(subject)?;
                let capture = self.target().insert_match_subject(value);
                captures.push((authored, subject, capture));
            }
            self.match_captures.reserve(captures.len());
            self.match_captures.extend(
                captures
                    .iter()
                    .map(|&(authored, _, capture)| (authored, capture)),
            );
            let subjects = self
                .target()
                .insert_match_captures(captures.iter().map(|&(_, _, capture)| capture));
            let source_arms = self.source.match_arms(dispatch.arms);
            let mut arms = Vec::with_capacity(source_arms.len());
            for arm in source_arms {
                let components = self.source.match_patterns(arm.patterns);
                if !components.is_empty() && components.len() != captures.len() {
                    return Err(Diagnostic::error("resolved match row lost a subject")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
                }
                let patterns = match (components, captures.as_slice()) {
                    ([], _) => arena::HandleSpan::empty(),
                    ([component], &[(_, subject, capture)]) => {
                        let pattern = self.lower_match_pattern(*component, subject, capture)?;
                        self.target().insert_match_patterns([pattern])
                    }
                    _ => {
                        let mut lowered_patterns = Vec::with_capacity(components.len());
                        for (&component, &(_, subject, capture)) in components.iter().zip(&captures)
                        {
                            lowered_patterns
                                .push(self.lower_match_pattern(component, subject, capture)?);
                        }
                        self.target().insert_match_patterns(lowered_patterns)
                    }
                };
                arms.push(typed::expression::TableMatchArm {
                    patterns,
                    guard: self.lower_value(arm.guard)?,
                    value: self.lower(arm.value)?,
                    source_span: arm.source_span,
                });
            }
            let arms = self.target().insert_match_arms(arms);
            Ok(self
                .target()
                .insert(typed::expression::ExpressionNode::Match(
                    typed::expression::TableMatchExpression { subjects, arms },
                )))
        })();
        self.match_captures.truncate(outer_captures);
        lowered
    }

    fn lower_match_pattern(
        &mut self,
        component: resolved::expression::MatchPattern,
        subject: resolved::expression::ExpressionHandle,
        capture: Handle<typed::expression::CompletedValueCapture>,
    ) -> Result<typed::expression::MatchPattern, Diagnostic> {
        match component {
            resolved::expression::MatchPattern::Value(value) => Ok(
                typed::expression::MatchPattern::Value(self.lower_value(value)?),
            ),
            resolved::expression::MatchPattern::Wildcard => {
                Ok(typed::expression::MatchPattern::Wildcard)
            }
            resolved::expression::MatchPattern::Destructure(pattern)
                if pattern.subject_binding.is_valid() =>
            {
                // Uses of a whole-value binding already name this capture.
                // Binding the subject performs no run-time test.
                Ok(typed::expression::MatchPattern::Wildcard)
            }
            resolved::expression::MatchPattern::Destructure(pattern) => {
                Ok(typed::expression::MatchPattern::Destructure(
                    self.lower_destructure_pattern(pattern, subject, capture, None)?,
                ))
            }
        }
    }

    fn lower_destructure_pattern(
        &mut self,
        pattern: resolved::expression::TableDestructurePattern,
        subject: resolved::expression::ExpressionHandle,
        capture: Handle<typed::expression::CompletedValueCapture>,
        completed_subject: Option<typed::expression::ExpressionHandle>,
    ) -> Result<typed::expression::TableDestructurePattern, Diagnostic> {
        let program = self.program.ok_or_else(|| {
            Diagnostic::error(
                "structural match predicates require their resolved declaration context",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?;
        if !pattern.condition.is_valid() {
            return Err(
                Diagnostic::error("structural match has no resolved executable predicate")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect),
            );
        }
        let application_type =
            self.lower_application_type(pattern.application_type, pattern.head)?;
        let head = self.lower_value(pattern.head)?;
        let case = expression_table(self.target_trees)
            .name_path_node(head)
            .map(|name| name.symbol)
            .filter(|symbol| {
                symbol.is_valid()
                    && program.symbols.get(*symbol).kind == symbols::SymbolKind::Variant
            });
        let written = self.source.match_fields(pattern.fields);
        let fields = if written.is_empty() {
            Vec::new()
        } else {
            let mut fields = Vec::with_capacity(written.len());
            // A sum has no record roster. Its selected case owns the
            // fields, even if an arm never reads the bound names.
            let placed = if let Some(symbol) = case {
                let payload = crate::patterns::data_patterns::selected_case(
                    program,
                    symbol,
                    program.symbols.name(symbol),
                    self.source.source_span(pattern.head),
                )?;
                Some(crate::patterns::data_patterns::case_field_rows(
                    self.source,
                    subject,
                    written,
                    &payload,
                )?)
            } else {
                let record = self.types_at(program, subject).record(subject)?;
                crate::patterns::data_patterns::field_rows(self.source, subject, written, record)?
            };
            let written = if placed.is_some() { &[][..] } else { written };
            for row in placed
                .into_iter()
                .flat_map(|placed| placed.fields)
                .filter(|row| row.written)
            {
                use typed::expression::MatchFieldAction;
                let action = match &row.action {
                    resolved::expression::MatchFieldAction::Bind(binding) => {
                        MatchFieldAction::Bind(lower_name(binding))
                    }
                    resolved::expression::MatchFieldAction::Equal(value) => {
                        MatchFieldAction::Equal(self.lower_value(*value)?)
                    }
                    resolved::expression::MatchFieldAction::Waive => MatchFieldAction::Waive,
                };
                fields.push(typed::expression::TableMatchField {
                    component: language_core::PatternComponent::Fields,
                    member: lower_name(&row.field.name),
                    field_symbol: row.field.symbol,
                    action,
                });
            }
            for field in written {
                use typed::expression::MatchFieldAction;
                let action = match &field.action {
                    resolved::expression::MatchFieldAction::Bind(binding) => {
                        MatchFieldAction::Bind(lower_name(binding))
                    }
                    resolved::expression::MatchFieldAction::Equal(value) => {
                        MatchFieldAction::Equal(self.lower_value(*value)?)
                    }
                    resolved::expression::MatchFieldAction::Waive => MatchFieldAction::Waive,
                };
                fields.push(typed::expression::TableMatchField {
                    component: field.component,
                    member: lower_name(&field.member),
                    field_symbol: field.field_symbol,
                    action,
                });
            }
            fields
        };
        let guard = self.lower_value(pattern.guard)?;
        let predicate = self.lower_value(pattern.condition)?;
        use typed::expression::{
            BinaryOperator, ExpressionNode, TableBinaryExpression, TableSavedSubject,
        };
        let saved = completed_subject.unwrap_or_else(|| {
            self.target()
                .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                    component: Default::default(),
                    capture,
                    pattern_head: head,
                }))
        });
        // structural_access.md: a case identity "must belong to the exact
        // selected sum type; matching case spellings in another type supply
        // no authority."
        if let Some(case) = case {
            use resolved::types::TypeReference;
            // A subject that names a declared value has that declared type.
            // Any other subject, such as a call, has the type it evaluates to.
            let declared =
                super::super::member_binding::declared_type(program, self.source, subject, 0);
            let inferred = match declared {
                Some(_) => None,
                None => self.types_at(program, subject).infer(subject)?,
            };
            let selected = match declared {
                Some(mut reference) => {
                    loop {
                        reference = crate::expressions::call_results::peel(program, reference);
                        if let TypeReference::Generic(application) = reference
                            && program.symbols.sealed_intrinsic(application.base_symbol)
                                == Some(
                                    language_core::sealed_intrinsics::SealedIntrinsic::LayoutStorageData,
                                )
                            && let [semantic, _policy] =
                                program.child_type_references(application.arguments)
                        {
                            reference = semantic;
                            continue;
                        }
                        break;
                    }
                    match reference {
                        TypeReference::Named { symbol, .. } => Some(*symbol),
                        TypeReference::Generic(application) => Some(application.base_symbol),
                        _ => None,
                    }
                }
                None => inferred.and_then(|mut carrier| {
                    loop {
                        carrier = self
                            .target_trees
                            .type_reference_table
                            .peeled_type_reference(carrier);
                        if let Some(layout) = self.target_trees.layout_storage_arguments(carrier) {
                            carrier = layout.semantic_type;
                            continue;
                        }
                        break;
                    }
                    self.target_trees
                        .type_reference_table
                        .type_head_symbol(carrier)
                }),
            };
            let owner = program.symbols.get(case).parent;
            if selected.is_some_and(|selected| {
                selected.is_valid()
                    && selected != owner
                    && program.symbols.get(selected).kind == symbols::SymbolKind::Data
            }) {
                // The refusal names the subject's type as the program wrote it.
                let carrier = match (declared, inferred) {
                    (Some(declared), _) => {
                        let mut types = self.types_at(program, subject);
                        match types.lower_type(types.source_owner, declared) {
                            Ok(carrier) => self.target_trees.display_type_reference(carrier),
                            Err(_) => declared.display_name(),
                        }
                    }
                    (None, Some(carrier)) => self.target_trees.display_type_reference(carrier),
                    (None, None) => unreachable!("a selected carrier came from one of the two"),
                };
                return Err(Diagnostic::error(format!(
                    "match pattern does not select a record or case of its subject's exact \
                     carrier: `{}::{}` is not a case of `{carrier}`",
                    program.symbols.name(owner),
                    program.symbols.name(case),
                ))
                .with_source_span(self.source.source_span(pattern.head)));
            }
        }
        let condition = if case.is_some() {
            let tag = self
                .target()
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                    left: saved,
                    operator: BinaryOperator::CaseMembership,
                    right: head,
                }));
            self.target()
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                    left: tag,
                    operator: BinaryOperator::And,
                    right: predicate,
                }))
        } else {
            predicate
        };
        let fields = if fields.is_empty() {
            arena::HandleSpan::empty()
        } else {
            self.target().insert_match_fields(fields)
        };
        let proof_selectors = if pattern.proof_selectors.is_empty() {
            arena::HandleSpan::empty()
        } else {
            let lowered_selectors = self
                .source
                .match_proof_selectors(pattern.proof_selectors)
                .iter()
                .map(|selector| typed::statement::OutcomeProofSelector {
                    output_field: lower_name(&selector.output_field),
                    binding: lower_name(&selector.binding),
                })
                .collect::<Vec<_>>();
            self.target()
                .insert_match_proof_selectors(lowered_selectors)
        };
        Ok(typed::expression::TableDestructurePattern {
            application_type,
            head,
            fields,
            has_rest: pattern.has_rest,
            guard,
            condition,
            proof_selectors,
        })
    }

    pub(crate) fn lower_transition_pattern(
        &mut self,
        retained: resolved::statement::TransitionPattern,
    ) -> Result<typed::statement::TransitionPattern, Diagnostic> {
        let subject = self.lower_value(retained.subject)?;
        let pattern = self.lower_destructure_pattern(
            retained.pattern,
            retained.subject,
            Handle::invalid(),
            Some(subject),
        )?;
        Ok(typed::statement::TransitionPattern {
            is_structural: retained.is_structural,
            subject,
            pattern,
        })
    }

    pub(crate) fn lower_saved_subject(
        &mut self,
        saved: resolved::expression::TableSavedSubject,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let definition = self.source.match_subject(saved.capture);
        if definition.purpose == resolved::expression::SubjectCapturePurpose::Transition {
            // This is an alias of the dispatch's already completed local, not
            // another expression-match capture or an additional evaluation.
            let subject = self.lower_value(definition.subject)?;
            if saved.component == language_core::PatternComponent::Fields {
                return Ok(subject);
            }
            if !matches!(
                self.target().expression(subject),
                typed::expression::ExpressionNode::Name(_)
            ) {
                return Err(Diagnostic::error(
                    "transition case component lost its completed subject local",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
            }
            let copy = self.target().insert_copy(subject);
            self.target().set_pattern_component(copy, saved.component);
            return Ok(copy);
        }
        let capture = self
            .match_captures
            .iter()
            .rev()
            .find_map(|(source, target)| (*source == saved.capture).then_some(*target))
            .ok_or_else(|| {
                Diagnostic::error("saved subject has no enclosing typed match capture")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
        let pattern_head = self.lower_value(saved.pattern_head)?;
        Ok(self
            .target()
            .insert(typed::expression::ExpressionNode::SavedSubject(
                typed::expression::TableSavedSubject {
                    component: saved.component,
                    capture,
                    pattern_head,
                },
            )))
    }
}
