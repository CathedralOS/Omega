// Postfix calls, indexing, ranges, and array literal helpers for `Machine`.

use super::*;

impl Machine {
    /// Postfix calls, indexes, member projections and casts, applied left
    /// to right to the operand parsed so far.
    #[inline]
    pub(super) fn suffixes<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        mut expression: ExpressionHandle,
        mut input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        while let Some(code) = input.first_compact_kind() {
            match code.0 {
                COLON_COLON if input.at_expression_arguments() => {
                    let (machine_arguments, rest) = try_parse_static_machine_arguments(
                        syntax_trees,
                        input,
                    )?
                    .ok_or_else(|| {
                        input.error_here("expected explicit generic arguments followed by a call")
                    })?;
                    let after_open = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                    return self.begin_arguments(
                        syntax_trees,
                        context.expression,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments,
                            context,
                        },
                        after_open,
                        source_start,
                    );
                }
                LEFT_PAREN => {
                    let after_open = input.after_raw_prefix(1);
                    return self.begin_arguments(
                        syntax_trees,
                        context.expression,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context,
                        },
                        after_open,
                        source_start,
                    );
                }
                LEFT_BRACKET => {
                    let operator_span = input.current_source_span();
                    let input = input.after_raw_prefix(1);
                    let site = IndexSite {
                        source_start,
                        collection: expression,
                        operator_span,
                        context,
                    };
                    if let Some(end_inclusive) = range_separator(&input) {
                        return self.range_end(
                            syntax_trees,
                            site,
                            ExpressionHandle::invalid(),
                            end_inclusive,
                            input,
                        );
                    }
                    if self.inline_depth < MAX_INLINE_DEPTH {
                        let index_depth = input.depth();
                        let mut cursor = input.deepen()?;
                        let frame_base = self.frames.len();
                        let index_base = self.pending_indexes.len();
                        let prev_inline_parent = self.inline_parent;
                        let prev_inline_depth = self.inline_depth;
                        self.inline_parent = InlineParent::Isolated;
                        self.inline_depth = prev_inline_depth + 1;
                        let step = self.parse_expr_inline(
                            syntax_trees,
                            ExprMode::Full,
                            context.expression.value().boolean(),
                            0,
                            index_depth,
                            &mut cursor,
                        );
                        self.inline_parent = prev_inline_parent;
                        self.inline_depth = prev_inline_depth;
                        match step {
                            InlineStep::Value(index_value) => {
                                if let Some(end_inclusive) = range_separator(&cursor) {
                                    return self.range_end(
                                        syntax_trees,
                                        site,
                                        index_value,
                                        end_inclusive,
                                        cursor,
                                    );
                                }
                                return self.finish_index(syntax_trees, site, index_value, cursor);
                            }
                            InlineStep::Descend(descent) => {
                                self.pending_indexes.insert(index_base, site);
                                self.insert_frame_at(frame_base, Frame::IndexStart);
                                return Ok(Step::Descend(descent, cursor));
                            }
                            InlineStep::Error => return Err(self.take_error()),
                        }
                    }
                    self.pending_indexes.push(site);
                    self.frames.push(Frame::IndexStart);
                    return Ok(Step::Descend(
                        Descent::Expression(context.expression.value()),
                        input,
                    ));
                }
                DOT => {
                    (expression, input) = parse_member_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                // Accesses form the operand before its prefixes. A cast then
                // applies to that completed operand, including a formed borrow.
                AS if context.stage == SuffixStage::AfterPrefixes => {
                    (expression, input) = parse_cast_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                _ => break,
            }
        }
        Ok(Step::Value(expression, input))
    }

    /// The separator after an index start (or right after `[`) makes the
    /// index a range; parse its optional end.
    pub(super) fn range_end<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        site: IndexSite,
        start: ExpressionHandle,
        end_inclusive: bool,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let separator_input = input;
        let input = take_range_separator(input, end_inclusive)?;
        if input.at_punctuation(PunctuationKind::RightBracket) {
            if end_inclusive {
                return Err(separator_input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::InclusiveRangeMissingEnd,
                    "inclusive range `..=` requires an end expression",
                ));
            }
            let range =
                syntax_trees
                    .expressions
                    .insert(ExpressionNode::Range(TableRangeExpression {
                        start,
                        end: ExpressionHandle::invalid(),
                        end_inclusive,
                    }));
            return self.finish_index(syntax_trees, site, range, input);
        }
        self.pending_indexes.push(site);
        self.frames.push(Frame::IndexEnd {
            start,
            end_inclusive,
        });
        Ok(Step::Descend(
            Descent::Expression(site.context.expression.value()),
            input,
        ))
    }

    pub(super) fn finish_index<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        site: IndexSite,
        index: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        let input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Indexed(TableIndexedExpression {
                collection: site.collection,
                index,
            }),
            site.operator_span,
        );
        if matches!(
            input.first_compact_kind().map(|kind| kind.0),
            Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
        ) {
            self.suffixes(
                syntax_trees,
                site.context,
                expression,
                input,
                site.source_start,
            )
        } else {
            Ok(Step::Value(expression, input))
        }
    }

    /// Publish the completed list only after its closing delimiter was accepted.
    pub(super) fn finish_values(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        value_base: usize,
    ) -> HandleSpan<ExpressionHandle> {
        if value_base == self.pending_values.len() {
            return HandleSpan::empty();
        }
        syntax_trees
            .expressions
            .insert_expression_handles(self.pending_values.drain(value_base..))
    }

    pub(super) fn finish_array_literal<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        byte_start: usize,
        value_base: usize,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let rest = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
        let closing = input.current_source_span();
        let source = SourceSpan::new(closing.source_id, Span::new(byte_start, closing.span.end));
        let values = self.finish_values(syntax_trees, value_base);
        let expression = spanned(syntax_trees, ExpressionNode::ArrayLiteral(values), source);
        Ok(Step::Value(expression, rest))
    }

    /// Starts a call's argument list just after its `(`.
    pub(super) fn begin_arguments<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        purpose: ArgumentsPurpose,
        mut input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
        const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
        const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

        let frame = ArgumentsFrame {
            source_start,
            value_base: self.pending_values.len(),
            purpose,
        };
        if matches!(
            input.first_compact_kind().map(|kind| kind.0),
            Some(RIGHT_PAREN | SEMICOLON)
        ) {
            return self.finish_arguments(syntax_trees, frame, input);
        }

        let context = context.value();
        // O(1)-stack inline fast path for flat calls `foo(a, b, c)` whose arguments
        // do not suspend onto the heap frame stack.
        if self.inline_depth < MAX_INLINE_DEPTH {
            let argument_context = context.boolean();
            loop {
                let argument_depth = input.depth();
                let mut cursor = input.deepen()?;
                let frame_base = self.frames.len();
                let call_base = self.pending_calls.len();
                let prev_inline_parent = self.inline_parent;
                let prev_inline_depth = self.inline_depth;
                self.inline_parent = InlineParent::Isolated;
                self.inline_depth = prev_inline_depth + 1;
                let step = self.parse_expr_inline(
                    syntax_trees,
                    ExprMode::Full,
                    argument_context,
                    0,
                    argument_depth,
                    &mut cursor,
                );
                self.inline_parent = prev_inline_parent;
                self.inline_depth = prev_inline_depth;
                match step {
                    InlineStep::Value(argument_value) => {
                        self.pending_values.push(argument_value);
                        if cursor.first_compact_kind().map(|kind| kind.0) == Some(COMMA) {
                            let next = cursor.after_raw_prefix(1);
                            if next.first_compact_kind().map(|kind| kind.0) != Some(RIGHT_PAREN) {
                                input = next;
                                continue;
                            }
                            cursor = next;
                        }
                        return self.finish_arguments(syntax_trees, frame, cursor);
                    }
                    InlineStep::Descend(descent) => {
                        let call_len = self.pending_calls.len();
                        self.pending_calls.push(frame);
                        if call_base < call_len {
                            self.pending_calls[call_base..=call_len].rotate_right(1);
                        }
                        self.insert_frame_at(frame_base, Frame::Arguments(context));
                        return Ok(Step::Descend(descent, cursor));
                    }
                    InlineStep::Error => return Err(self.take_error()),
                }
            }
        }

        self.pending_calls.push(frame);
        self.frames.push(Frame::Arguments(context));
        Ok(Step::Descend(Descent::Expression(context), input))
    }

    pub(super) fn finish_arguments<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: ArgumentsFrame,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let ((evidence_arguments, closing), input) = finish_argument_lanes(syntax_trees, input)?;
        let arguments = self.finish_values(syntax_trees, frame.value_base);
        debug_assert_eq!(frame.source_start.source_id, closing.source_id);
        let source = SourceSpan::new(
            frame.source_start.source_id,
            Span::new(frame.source_start.span.start, closing.span.end),
        );
        match frame.purpose {
            ArgumentsPurpose::Call {
                callee,
                machine_arguments,
                context,
            } => {
                let expression = build_call_expression_handle(
                    syntax_trees,
                    callee,
                    machine_arguments,
                    arguments,
                    evidence_arguments,
                    source,
                )?;
                if let Some(qualifiers) = input.file_qualifiers() {
                    qualifiers.mark_build_call(syntax_trees, expression);
                }
                const COLON_COLON: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
                const LEFT_PAREN: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
                const LEFT_BRACKET: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
                const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
                const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);
                if matches!(
                    input.first_compact_kind().map(|kind| kind.0),
                    Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                ) {
                    self.suffixes(syntax_trees, context, expression, input, frame.source_start)
                } else {
                    Ok(Step::Value(expression, input))
                }
            }
            ArgumentsPurpose::AppliedRequirement {
                receiver,
                target,
                machine_arguments,
            } => {
                let call = syntax_trees.expressions.insert_spanned(
                    ExpressionNode::Call(std::sync::Arc::new(TableCallExpression {
                        callee: ExpressionHandle::invalid(),
                        receiver,
                        target,
                        target_is_static: true,
                        is_runtime_invoke: false,
                        lifetime_arguments: machine_arguments.lifetimes,
                        machine_arguments: machine_arguments.arguments,
                        arguments,
                        evidence_arguments,
                        operational_acknowledgement: Default::default(),
                    })),
                    source,
                );
                Ok(Step::Value(call, input))
            }
        }
    }
}
