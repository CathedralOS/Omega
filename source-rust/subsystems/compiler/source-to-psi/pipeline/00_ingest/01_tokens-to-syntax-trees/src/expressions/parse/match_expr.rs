// Match expression arms, pattern destructuring, and outcome proof selectors for `Machine`.

use super::*;

impl Machine {
    pub(super) fn match_value<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        state: MatchFrame,
        value: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match state.phase {
            MatchPhase::Subject => {
                self.pending_subjects
                    .push(syntax_trees.expressions.insert_match_subject(value));
                let mut input = input;
                if state.tuple {
                    if input.at_punctuation(PunctuationKind::Comma) {
                        input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                        if !input.at_punctuation(PunctuationKind::RightParen) {
                            self.pending_matches.push(state);
                            self.frames.push(Frame::Match);
                            return Ok(Step::Descend(
                                Descent::Expression(ExpressionContext::NoStructLiteral),
                                input,
                            ));
                        }
                    }
                    input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
                }
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.match_arms(syntax_trees, state, input)
            }
            MatchPhase::Condition => self.match_after_pattern(syntax_trees, state, value, input),
            MatchPhase::Value(guard) => self.match_arm(syntax_trees, state, guard, value, input),
        }
    }

    pub(super) fn match_arms<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: MatchFrame,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        if !input.at_punctuation(PunctuationKind::RightBrace) {
            state.arm_start_token = input.token_position();
            let subjects = &self.pending_subjects[state.subject_base..];
            if subjects.is_empty() {
                if input.at_contextual("_") {
                    return self.match_after_pattern(
                        syntax_trees,
                        state,
                        ExpressionHandle::invalid(),
                        input.take_contextual("_")?,
                    );
                }
                state.phase = MatchPhase::Condition;
                self.pending_matches.push(state);
                self.frames.push(Frame::Match);
                return Ok(Step::Descend(
                    Descent::Expression(ExpressionContext::NoStructLiteral),
                    input,
                ));
            }
            let (guard, rest) = parse_dispatch_row(
                syntax_trees,
                input,
                subjects.iter().copied(),
                &mut self.pending_patterns,
                &mut self.pending_bindings,
            )?;
            return self.match_after_pattern(syntax_trees, state, guard, rest);
        }
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        if self.pending_arms.len() == state.arm_base {
            return Err(input.error_here("match expression must have at least one arm"));
        }
        let subjects = if self.pending_subjects.len() == state.subject_base {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_match_captures(self.pending_subjects.drain(state.subject_base..))
        };
        let arms = syntax_trees
            .expressions
            .insert_match_arms(self.pending_arms.drain(state.arm_base..));
        let expression =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Match(TableMatchExpression {
                    subjects,
                    arms,
                }));
        syntax_trees.expressions.set_source_span(
            expression,
            input.source_span_from_token(state.match_start_token),
        );
        Ok(Step::Value(expression, input))
    }

    pub(super) fn match_after_pattern<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: MatchFrame,
        guard: ExpressionHandle,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let rest = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
        if rest.at_punctuation(PunctuationKind::LeftBrace) {
            let (block, rest) = crate::statements::sequence::parse_block_value(syntax_trees, rest)?;
            return self.match_arm(syntax_trees, state, guard, block, rest);
        }
        state.phase = MatchPhase::Value(guard);
        self.pending_matches.push(state);
        self.frames.push(Frame::Match);
        Ok(Step::Descend(
            Descent::Expression(ExpressionContext::Default),
            rest,
        ))
    }

    pub(super) fn match_arm<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        state: MatchFrame,
        guard: ExpressionHandle,
        value: ExpressionHandle,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let value = rewrite_row_bindings(
            syntax_trees,
            value,
            &self.pending_bindings[state.binding_base..],
        );
        self.pending_bindings.truncate(state.binding_base);
        let patterns = syntax_trees.expressions.insert_match_patterns(
            self.pending_patterns
                .drain(state.pattern_base..)
                .map(|slot| slot.pattern),
        );
        self.pending_arms.push(TableMatchArm {
            patterns,
            guard,
            value,
            source_span: rest.source_span_from_token(state.arm_start_token),
        });
        self.match_arms(syntax_trees, state, rest.after_dispatch_arm()?)
    }

    /// The fields of a destructure pattern after its `{`: `member`,
    /// `member as binding`, `member: value` and `..`, then outcome proof
    /// selectors after `;`. `after_field` is set when a field was just
    /// finished and its separating comma has not been read yet.
    pub(super) fn destructure_fields<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut input: Input<'tokens, 'source>,
        mut after_field: bool,
    ) -> StepResult<'tokens, 'source> {
        loop {
            if after_field {
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                } else {
                    break;
                }
            }
            after_field = true;
            if input.at_punctuation(PunctuationKind::RightBrace)
                || input.at_punctuation(PunctuationKind::Semicolon)
            {
                break;
            }
            if input.at_punctuation(PunctuationKind::DotDot) {
                self.match_has_rest = true;
                input = input.take_punctuation(PunctuationKind::DotDot, "..")?;
                continue;
            }
            let (member, rest) = input.take_identifier()?;
            let (action, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
                let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                self.pending_destructure_members.push(member);
                self.frames.push(Frame::DestructureField);
                return Ok(Step::Descend(
                    Descent::Expression(ExpressionContext::NoStructLiteral),
                    rest,
                ));
            } else if rest.at_keyword(KeywordKind::As) {
                let rest = rest.take_keyword(KeywordKind::As, "as")?;
                if rest.at_contextual("_") {
                    (MatchFieldAction::Waive, rest.take_contextual("_")?)
                } else {
                    let (binding, rest) = rest.take_identifier()?;
                    (MatchFieldAction::Bind(binding), rest)
                }
            } else {
                (MatchFieldAction::Bind(member.clone()), rest)
            };
            self.push_destructure_field(syntax_trees, member, action)?;
            input = rest;
        }

        let proof_selectors = if input.at_punctuation(PunctuationKind::Semicolon) {
            input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            // Selectors contain no nested expressions. The suffix stays
            // contiguous and only commits once its closing brace is read.
            syntax_trees
                .statements
                .try_insert_outcome_proof_selectors(|selectors| {
                    while !input.at_punctuation(PunctuationKind::RightBrace) {
                        let (selector, rest) =
                            take_outcome_proof_selector(input, selectors.inserted())?;
                        selectors.insert(selector);
                        let Some(next) = rest.take_comma()? else {
                            input = rest;
                            break;
                        };
                        input = next;
                    }
                    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
                    Ok(())
                })?
        } else {
            input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
            HandleSpan::empty()
        };
        let fields = if self.pending_match_fields.is_empty() {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_match_fields(self.pending_match_fields.drain(..))
        };
        Ok(Step::Fields(
            DestructureFields {
                fields,
                has_rest: self.match_has_rest,
                proof_selectors,
            },
            input,
        ))
    }

    pub(super) fn push_destructure_field(
        &mut self,
        syntax_trees: &SyntaxTrees,
        member: Identifier,
        action: MatchFieldAction,
    ) -> Result<(), ParseError> {
        if member.as_str(syntax_trees) == "case" {
            return Err(ParseError::at_source_span(
                "the `case` pattern selector is retired; hold the sum in a record field and match that field instead",
                member.source_span(),
            ));
        }
        self.pending_match_fields.push(TableMatchField {
            member,
            component: language_core::PatternComponent::Fields,
            selector: language_core::PatternSelector::Name,
            action,
        });
        Ok(())
    }
}

fn take_outcome_proof_selector<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    prior: &[TableOutcomeProofSelector],
) -> ParseResult<'tokens, 'source, TableOutcomeProofSelector> {
    let (output_field, rest) = input.take_identifier()?;
    let (binding, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
        let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
        rest.take_identifier()?
    } else {
        (output_field.clone(), rest)
    };
    let output_name = output_field.as_str(&input);
    let binding_name = binding.as_str(&input);
    let mut repeated_binding = false;
    for selector in prior {
        // A repeated output takes precedence over a repeated local name.
        if selector.output_field.as_str(&input) == output_name {
            return Err(input.error_here(format!(
                "outcome proof selector `{output_name}` is bound more than once in this arm"
            )));
        }
        repeated_binding = repeated_binding || selector.binding.as_str(&input) == binding_name;
    }
    if binding_name == "_" {
        return Err(input.error_here("omit an outcome proof selector instead of binding it to `_`"));
    }
    if repeated_binding {
        return Err(input.error_here(format!(
            "outcome evidence term `{binding_name}` is bound more than once in this arm"
        )));
    }
    Ok((
        TableOutcomeProofSelector {
            output_field,
            binding,
        },
        rest,
    ))
}
