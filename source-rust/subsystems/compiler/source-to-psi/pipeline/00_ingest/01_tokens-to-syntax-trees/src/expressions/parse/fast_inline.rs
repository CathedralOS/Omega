// Inline Pratt expression and operand fast path for `Machine`.

use super::*;

pub(super) struct InlineExprFrame {
    pub(super) mode: ExprMode,
    pub(super) context: ExpressionContext,
    pub(super) flags: u8,
    pub(super) depth: u16,
    pub(super) base: usize,
}

impl Machine {
    /// Unified iterative Pratt expression parser: handles logical, comparison,
    /// membership (`in`), bitwise, shift (`<<`, `>>`), and arithmetic chains in
    /// one tight loop backed by a 256-entry `INFIX_TABLE`, passing `&mut Input`
    /// and returning 12-byte `InlineStep` in registers.
    pub(super) fn parse_expr_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mode: ExprMode,
        context: ExpressionContext,
        flags: u8,
        depth: u16,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        let base = self.operators.len();
        let frame_base = self.frames.len();
        let prev_inline_base = self.inline_op_base;
        self.inline_op_base = base;

        match self.parse_operand_inline(syntax_trees, context, input) {
            InlineStep::Value(expr) => {
                let result = self.continue_expr_inline(
                    syntax_trees,
                    InlineExprFrame {
                        mode,
                        context,
                        flags,
                        depth,
                        base,
                    },
                    expr,
                    input,
                );
                self.inline_op_base = prev_inline_base;
                result
            }
            InlineStep::Descend(descent) => {
                self.inline_op_base = prev_inline_base;
                self.insert_frame_at(
                    frame_base,
                    Frame::Expr {
                        mode,
                        context,
                        flags,
                        depth,
                        base: base as u32,
                    },
                );
                InlineStep::Descend(descent)
            }
            InlineStep::Error => {
                self.inline_op_base = prev_inline_base;
                InlineStep::Error
            }
        }
    }

    pub(super) fn continue_expr_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: InlineExprFrame,
        mut expression: ExpressionHandle,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        let InlineExprFrame {
            mode,
            context,
            mut flags,
            depth,
            base,
        } = frame;
        let prev_inline_base = self.inline_op_base;
        self.inline_op_base = base;

        while let Some(code) = input.first_compact_kind() {
            let entry = INFIX_TABLE[code.0 as usize];
            let (operator, precedence, operator_span, policy, after_operator) = match entry.tag {
                InfixTag::None => break,
                InfixTag::Regular => {
                    let precedence = entry.precedence;
                    if mode == ExprMode::ConstInteger && precedence < PREC_ARITH_MIN {
                        break;
                    }
                    if (flags & FLAG_ONLY_LOGICAL) != 0 && precedence >= PREC_ARITH_MIN {
                        break;
                    }
                    (
                        entry.operator,
                        precedence,
                        input.current_source_span(),
                        entry.policy,
                        input.after_raw_prefix(1),
                    )
                }
                InfixTag::Greater => {
                    if mode == ExprMode::ConstInteger {
                        break;
                    }
                    if (flags & FLAG_ONLY_LOGICAL) == 0
                        && let Some((right_shift_span, policy, after_shift)) =
                            take_right_shift(*input)
                    {
                        (
                            BinaryOperator::ShiftRight,
                            PREC_SHIFT,
                            right_shift_span,
                            policy,
                            after_shift,
                        )
                    } else {
                        (
                            BinaryOperator::Greater,
                            PREC_ORDERING,
                            input.current_source_span(),
                            ArithmeticDomain::Exact,
                            input.after_raw_prefix(1),
                        )
                    }
                }
                InfixTag::Identifier => {
                    if mode != ExprMode::Full
                        || !context.allows_membership()
                        || (flags & FLAG_ONLY_LOGICAL) != 0
                        || input.first_spelling_bytes() != Some(b"in")
                    {
                        break;
                    }
                    expression =
                        self.reduce_operators_above(syntax_trees, base, PREC_ARITH_MIN, expression);
                    match extend_membership(syntax_trees, expression, *input, context) {
                        Ok((membership_expression, after_membership)) => {
                            expression = membership_expression;
                            *input = after_membership;
                        }
                        Err(error) => {
                            self.inline_op_base = prev_inline_base;
                            return self.fail(error);
                        }
                    }
                    flags |= FLAG_ONLY_LOGICAL;
                    continue;
                }
            };

            if precedence == PREC_EQUALITY || precedence == PREC_ORDERING {
                expression =
                    self.reduce_operators_above(syntax_trees, base, PREC_ARITH_MIN, expression);
                if let Some(pending) = self.operators[base..].last()
                    && pending.precedence >= PREC_EQUALITY
                {
                    self.inline_op_base = prev_inline_base;
                    let message = if pending.operator == BinaryOperator::Less
                        && operator == BinaryOperator::Greater
                        && after_operator.at_punctuation(PunctuationKind::LeftParen)
                    {
                        "comparison operators cannot be chained without parentheses; use `name::<T>(...)` for a generic call"
                    } else {
                        "comparison operators cannot be chained without parentheses"
                    };
                    return self.fail(input.error_here(message));
                }
            }

            expression = self.reduce_operators_above(syntax_trees, base, precedence, expression);

            if policy != ArithmeticDomain::Exact && after_operator.constant_position() {
                self.inline_op_base = prev_inline_base;
                return self.fail(ParseError::at_source_span(
                    format!(
                        "the policy operator `{}{}` is not available in a constant expression yet; use it in executable machine code",
                        operator.display_name(),
                        policy.operator_suffix(),
                    ),
                    operator_span,
                ));
            }

            if precedence < PREC_ARITH_MIN {
                flags &= !FLAG_ONLY_LOGICAL;
            }

            self.operators.push(PendingOperator {
                left: expression,
                operator,
                precedence,
                span: operator_span,
                policy,
            });

            *input = after_operator;
            let frame_base = self.frames.len();
            match self.parse_operand_inline(syntax_trees, context, input) {
                InlineStep::Value(next_expression) => {
                    expression = next_expression;
                }
                InlineStep::Descend(descent) => {
                    self.inline_op_base = prev_inline_base;
                    self.insert_frame_at(
                        frame_base,
                        Frame::Expr {
                            mode,
                            context,
                            flags,
                            depth,
                            base: base as u32,
                        },
                    );
                    return InlineStep::Descend(descent);
                }
                InlineStep::Error => {
                    self.inline_op_base = prev_inline_base;
                    return InlineStep::Error;
                }
            }
        }

        self.inline_op_base = prev_inline_base;
        expression = self.reduce_operators_above(syntax_trees, base, 0, expression);
        let mut finished = input.with_depth(depth);
        if (flags & FLAG_RESTORE_CONSTANT) != 0 {
            finished = finished.with_constant_position((flags & FLAG_SAVED_CONSTANT) != 0);
        }
        *input = finished;
        InlineStep::Value(expression)
    }

    /// Hot-path operand parser: inlines the 1-byte unary-prefix pre-filter,
    /// bare identifier / integer / boolean primaries, and `.member` / non-postfix
    /// fast exits without copying 48B `Input` or 80B `Result<Step, ParseError>`.
    #[inline]
    pub(super) fn parse_operand_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);
        const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
        const TRUE: u8 = CompactTokenKind::encode_keyword(KeywordKind::True);
        const FALSE: u8 = CompactTokenKind::encode_keyword(KeywordKind::False);

        let code = loop {
            let Some(code) = input.first_compact_kind() else {
                return self.fail(input.error_here("expected expression"));
            };
            if code.0 == CompactTokenKind::IDENTIFIER
                && input.first_spelling_bytes() == Some(b"move")
            {
                let after_move = input.restarted_after_first();
                if after_move.first_compact_kind().map(|kind| kind.0)
                    == Some(CompactTokenKind::IDENTIFIER)
                {
                    *input = after_move;
                    continue;
                }
            }
            if may_start_unary_prefix(code, input) {
                return self.descend_unary_with_prefix(syntax_trees, context, input);
            }
            break code;
        };

        let start_input = *input;
        let mut expression = if code.0 == CompactTokenKind::IDENTIFIER {
            let after_first = start_input.restarted_after_first();
            let next_code = after_first.first_compact_kind().map(|kind| kind.0);
            // `zero_value::<T>()` needs `::`, `spawn { ... }` needs `{`, and `utf16 "..."`
            // needs a string literal; all other identifiers skip source-text inspection.
            if next_code == Some(COLON_COLON)
                || next_code == Some(CompactTokenKind::STRING_LITERAL)
                || (context.allows_struct_literal() && next_code == Some(LEFT_BRACE))
                || (context.allows_type_expression()
                    && (next_code == Some(LESS)
                        || (next_code == Some(CompactTokenKind::IDENTIFIER)
                            && after_first.first_spelling_bytes() == Some(b"in"))))
            {
                return self.descend_postfix_slow(
                    syntax_trees,
                    PostfixContext {
                        expression: context,
                        stage: SuffixStage::AfterPrefixes,
                    },
                    input,
                );
            }
            let source_span = start_input.current_source_span();
            let name = start_input.identifier_at(source_span);
            let member = syntax_trees.expressions.append_identifier_path_member(name);
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::Name {
                    members: HandleSpan::from_parts(member, 1),
                    application: None,
                },
                source_span,
            );
            match next_code {
                Some(LEFT_PAREN) => {
                    let after_open = after_first.after_raw_prefix(1);
                    return match self.begin_arguments(
                        syntax_trees,
                        context,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                        },
                        after_open,
                        source_span,
                    ) {
                        Ok(Step::Value(expression, rest)) => {
                            *input = rest;
                            InlineStep::Value(expression)
                        }
                        Ok(Step::Descend(descent, rest)) => {
                            *input = rest;
                            InlineStep::Descend(descent)
                        }
                        Ok(Step::Fields(..)) => {
                            unreachable!("begin_arguments never returns fields")
                        }
                        Err(error) => self.fail(error),
                    };
                }
                Some(DOT | LEFT_BRACKET | AS) => {
                    *input = after_first;
                    expression
                }
                _ => {
                    *input = after_first;
                    return InlineStep::Value(expression);
                }
            }
        } else if code.0 == PIPE
            && let Some((name, after_decl)) = start_input.try_take_simple_file_qualified(
                context.allows_struct_literal(),
                context.allows_type_expression(),
            )
        {
            let source_span = name.source_span();
            let member = syntax_trees.expressions.append_identifier_path_member(name);
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::Name {
                    members: HandleSpan::from_parts(member, 1),
                    application: None,
                },
                source_span,
            );
            let next_code = after_decl.first_compact_kind().map(|kind| kind.0);
            match next_code {
                Some(LEFT_PAREN) => {
                    let after_open = after_decl.after_raw_prefix(1);
                    return match self.begin_arguments(
                        syntax_trees,
                        context,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                        },
                        after_open,
                        source_span,
                    ) {
                        Ok(Step::Value(expression, rest)) => {
                            *input = rest;
                            InlineStep::Value(expression)
                        }
                        Ok(Step::Descend(descent, rest)) => {
                            *input = rest;
                            InlineStep::Descend(descent)
                        }
                        Ok(Step::Fields(..)) => {
                            unreachable!("begin_arguments never returns fields")
                        }
                        Err(error) => self.fail(error),
                    };
                }
                Some(DOT | LEFT_BRACKET | AS) => {
                    *input = after_decl;
                    expression
                }
                _ => {
                    *input = after_decl;
                    return InlineStep::Value(expression);
                }
            }
        } else if code.0 == CompactTokenKind::STRING_LITERAL {
            let source_span = start_input.current_source_span();
            let (value, rest) = match start_input.take_string_bytes() {
                Ok(parsed) => parsed,
                Err(error) => return self.fail(error),
            };
            let expression = syntax_trees
                .expressions
                .insert_spanned(ExpressionNode::String(value), source_span);
            *input = rest;
            let next_code = input.first_compact_kind().map(|kind| kind.0);
            if !matches!(
                next_code,
                Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
            ) {
                return InlineStep::Value(expression);
            }
            expression
        } else if code.0 == TRUE || code.0 == FALSE {
            let source_span = start_input.current_source_span();
            let expression = syntax_trees
                .expressions
                .insert_spanned(ExpressionNode::Boolean(code.0 == TRUE), source_span);
            *input = start_input.after_raw_prefix(1);
            let next_code = input.first_compact_kind().map(|kind| kind.0);
            if !matches!(
                next_code,
                Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
            ) {
                return InlineStep::Value(expression);
            }
            expression
        } else if let Some(integer_kind) = code.decode_integer_literal_kind() {
            let source_span = start_input.current_source_span();
            let spelling = start_input.first_spelling_str();
            match crate::literals::numbers::parse_integer_literal(spelling, integer_kind) {
                Ok(literal) => {
                    let expression = syntax_trees
                        .expressions
                        .insert_spanned(ExpressionNode::Integer(literal), source_span);
                    *input = start_input.after_raw_prefix(1);
                    let next_code = input.first_compact_kind().map(|kind| kind.0);
                    if !matches!(
                        next_code,
                        Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                    ) {
                        return InlineStep::Value(expression);
                    }
                    expression
                }
                Err(message) => {
                    return self.fail(ParseError::with_kind(
                        crate::ParseRefusalKind::InvalidIntegerLiteral,
                        message,
                        source_span,
                    ));
                }
            }
        } else if code.0 == LEFT_PAREN && self.inline_depth < MAX_INLINE_DEPTH {
            // Bounded-stack inline fast path for parenthesized expressions `(a + b)`.
            let inner = start_input.after_raw_prefix(1);
            let inner_depth = inner.depth();
            let mut deepened = match inner.deepen() {
                Ok(deepened_input) => deepened_input,
                Err(error) => return self.fail(error),
            };
            let frame_base = self.frames.len();
            let prev_inline_parent = self.inline_parent;
            let prev_inline_depth = self.inline_depth;
            self.inline_parent = InlineParent::Group {
                outer_op_base: self.inline_op_base,
            };
            self.inline_depth = prev_inline_depth + 1;
            let step = self.parse_expr_inline(
                syntax_trees,
                ExprMode::Full,
                context.grouped().boolean(),
                0,
                inner_depth,
                &mut deepened,
            );
            self.inline_parent = prev_inline_parent;
            self.inline_depth = prev_inline_depth;
            match step {
                InlineStep::Value(inner_expr) => {
                    const RIGHT_PAREN: u8 =
                        CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
                    if deepened.first_compact_kind().map(|kind| kind.0) == Some(RIGHT_PAREN) {
                        *input = deepened.after_raw_prefix(1);
                        let next_code = input.first_compact_kind().map(|kind| kind.0);
                        if !matches!(
                            next_code,
                            Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                        ) {
                            return InlineStep::Value(inner_expr);
                        }
                        inner_expr
                    } else {
                        // `(expr satisfies Trait::req)` or syntax error: resume Frame::Group.
                        match self.resume(syntax_trees, Frame::Group, inner_expr, deepened) {
                            Ok(Step::Value(expression, rest)) => {
                                *input = rest;
                                expression
                            }
                            Ok(Step::Descend(descent, rest)) => {
                                *input = rest;
                                return InlineStep::Descend(descent);
                            }
                            Ok(Step::Fields(..)) => unreachable!("group never returns fields"),
                            Err(error) => return self.fail(error),
                        }
                    }
                }
                InlineStep::Descend(descent) => {
                    // Inner expression suspended: place `Suffixes` then `Group` under its frames.
                    self.insert_frame_at(frame_base, Frame::Group);
                    self.insert_frame_at(
                        frame_base,
                        Frame::Suffixes {
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                            source_start_token: start_input.token_position(),
                        },
                    );
                    *input = deepened;
                    return InlineStep::Descend(descent);
                }
                InlineStep::Error => return InlineStep::Error,
            }
        } else {
            return self.descend_postfix_slow(
                syntax_trees,
                PostfixContext {
                    expression: context,
                    stage: SuffixStage::AfterPrefixes,
                },
                input,
            );
        };

        // Fast inline `.member` loop before falling back to full `suffixes` for calls/indexes/casts.
        while input.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
            match parse_member_suffix(syntax_trees, expression, *input) {
                Ok((next_expression, rest)) => {
                    expression = next_expression;
                    *input = rest;
                }
                Err(error) => return self.fail(error),
            }
        }

        let next_code = input.first_compact_kind().map(|kind| kind.0);
        if !matches!(
            next_code,
            Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
        ) {
            return InlineStep::Value(expression);
        }

        let source_start = start_input.current_source_span();
        match self.suffixes(
            syntax_trees,
            PostfixContext {
                expression: context,
                stage: SuffixStage::AfterPrefixes,
            },
            expression,
            *input,
            source_start,
        ) {
            Ok(Step::Value(expression, rest)) => {
                *input = rest;
                InlineStep::Value(expression)
            }
            Ok(Step::Descend(descent, rest)) => {
                *input = rest;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("suffixes never returns fields"),
            Err(error) => self.fail(error),
        }
    }

    #[inline(never)]
    pub(super) fn descend_postfix_slow<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        match self.descend_postfix(syntax_trees, context, *input) {
            Ok(Step::Value(expression, rest)) => {
                *input = rest;
                InlineStep::Value(expression)
            }
            Ok(Step::Descend(descent, rest)) => {
                *input = rest;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("postfix never returns fields"),
            Err(error) => self.fail(error),
        }
    }

    #[inline(never)]
    pub(super) fn descend_unary_with_prefix<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        const AT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::At);
        const BANG: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Exclamation);
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        let prefix_start = *input;
        if let Some(first_code) = prefix_start.first_compact_kind()
            && (first_code.0 == AT || first_code.0 == BANG)
        {
            let is_borrow = first_code.0 == AT;
            if !is_borrow
                || !context.allows_type_expression()
                || !crate::expressions::primary::starts_lifetime_reference_type(prefix_start)
            {
                let prefix_span = prefix_start.current_source_span();
                let after_op = prefix_start.restarted_after_first();
                let (access, cursor) = if is_borrow {
                    after_op.take_reference_access()
                } else {
                    (language_core::ReferenceAccess::Shared, after_op)
                };
                if cursor.first_compact_kind().map(|kind| kind.0)
                    == Some(CompactTokenKind::IDENTIFIER)
                    && !may_start_unary_prefix(
                        CompactTokenKind(CompactTokenKind::IDENTIFIER),
                        &cursor,
                    )
                {
                    let after_id = cursor.restarted_after_first();
                    let next_code = after_id.first_compact_kind().map(|kind| kind.0);
                    let can_fast_wrap = !matches!(
                        next_code,
                        Some(
                            COLON_COLON
                                | CompactTokenKind::STRING_LITERAL
                                | LEFT_PAREN
                                | LEFT_BRACKET
                        )
                    ) && !(context.allows_struct_literal()
                        && next_code == Some(LEFT_BRACE))
                        && !(context.allows_type_expression()
                            && (next_code == Some(LESS)
                                || (next_code == Some(CompactTokenKind::IDENTIFIER)
                                    && after_id.first_spelling_bytes() == Some(b"in"))))
                        && {
                            let mut probe = after_id;
                            let mut ok = true;
                            while probe.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
                                let after_dot = probe.restarted_after_first();
                                if after_dot.first_compact_kind().map(|kind| kind.0)
                                    != Some(CompactTokenKind::IDENTIFIER)
                                {
                                    ok = false;
                                    break;
                                }
                                probe = after_dot.restarted_after_first();
                            }
                            ok && !matches!(
                                probe.first_compact_kind().map(|kind| kind.0),
                                Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON)
                            )
                        };
                    if can_fast_wrap {
                        let id_span = cursor.current_source_span();
                        let name = cursor.identifier_at(id_span);
                        let member = syntax_trees.expressions.append_identifier_path_member(name);
                        let mut target = syntax_trees.expressions.insert_spanned(
                            ExpressionNode::Name {
                                members: HandleSpan::from_parts(member, 1),
                                application: None,
                            },
                            id_span,
                        );
                        let mut rest = after_id;
                        while rest.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
                            match parse_member_suffix(syntax_trees, target, rest) {
                                Ok((next_expr, next_rest)) => {
                                    target = next_expr;
                                    rest = next_rest;
                                }
                                Err(error) => return self.fail(error),
                            }
                        }
                        let tail_code = rest.first_compact_kind().map(|kind| kind.0);
                        debug_assert!(!matches!(
                            tail_code,
                            Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON)
                        ));
                        {
                            let wrapped = if is_borrow {
                                syntax_trees.expressions.insert_spanned(
                                    ExpressionNode::Borrow(
                                        syntax_trees::expression::TableBorrowExpression {
                                            target,
                                            access,
                                        },
                                    ),
                                    prefix_span,
                                )
                            } else {
                                syntax_trees.expressions.insert_spanned(
                                    ExpressionNode::Unary(
                                        syntax_trees::expression::TableUnaryExpression {
                                            operator:
                                                syntax_trees::expression::UnaryOperator::LogicalNot,
                                            operand: target,
                                        },
                                    ),
                                    prefix_span,
                                )
                            };
                            *input = rest;
                            if tail_code != Some(AS) {
                                return InlineStep::Value(wrapped);
                            }
                            return match self.suffixes(
                                syntax_trees,
                                PostfixContext {
                                    expression: context,
                                    stage: SuffixStage::AfterPrefixes,
                                },
                                wrapped,
                                rest,
                                prefix_span,
                            ) {
                                Ok(Step::Value(expression, after)) => {
                                    *input = after;
                                    InlineStep::Value(expression)
                                }
                                Ok(Step::Descend(descent, after)) => {
                                    *input = after;
                                    InlineStep::Descend(descent)
                                }
                                Ok(Step::Fields(..)) => {
                                    unreachable!("suffixes never returns fields")
                                }
                                Err(error) => self.fail(error),
                            };
                        }
                    }
                }
            }
        }
        let first_prefix = match take_unary_prefix(prefix_start, context) {
            Ok(prefix_entry) => prefix_entry,
            Err(error) => return self.fail(error),
        };
        let Some((first, mut cursor)) = first_prefix else {
            return self.descend_postfix_slow(
                syntax_trees,
                PostfixContext {
                    expression: context,
                    stage: SuffixStage::AfterPrefixes,
                },
                input,
            );
        };
        let source_start_token = prefix_start.token_position();
        let source_start = prefix_start.current_source_span();
        let base = self.prefixes.len();
        self.prefixes.push(first);
        while let Some(code) = cursor.first_compact_kind()
            && may_start_unary_prefix(code, &cursor)
        {
            match take_unary_prefix(cursor, context) {
                Ok(Some((prefix, rest))) => {
                    self.prefixes.push(prefix);
                    cursor = rest;
                }
                Ok(None) => break,
                Err(error) => return self.fail(error),
            }
        }
        let frame_base = self.frames.len();
        match self.descend_postfix(
            syntax_trees,
            PostfixContext {
                expression: context,
                stage: SuffixStage::BeforePrefixes,
            },
            cursor,
        ) {
            Ok(Step::Value(mut expression, rest)) => {
                while self.prefixes.len() > base {
                    let prefix = self.prefixes.pop().expect("prefix above its base");
                    match apply_unary_prefix(syntax_trees, expression, prefix) {
                        Ok(applied) => expression = applied,
                        Err(error) => return self.fail(error),
                    }
                }
                match self.suffixes(
                    syntax_trees,
                    PostfixContext {
                        expression: context,
                        stage: SuffixStage::AfterPrefixes,
                    },
                    expression,
                    rest,
                    source_start,
                ) {
                    Ok(Step::Value(expression, rest)) => {
                        *input = rest;
                        InlineStep::Value(expression)
                    }
                    Ok(Step::Descend(descent, rest)) => {
                        *input = rest;
                        InlineStep::Descend(descent)
                    }
                    Ok(Step::Fields(..)) => unreachable!("suffixes never returns fields"),
                    Err(error) => self.fail(error),
                }
            }
            Ok(Step::Descend(descent, next)) => {
                self.insert_frame_at(
                    frame_base,
                    Frame::Unary {
                        base: base as u32,
                        context,
                        source_start_token,
                    },
                );
                *input = next;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("postfix never returns fields"),
            Err(error) => self.fail(error),
        }
    }
}
