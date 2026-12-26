// Primary expressions, qualified path heads, and struct literals for `Machine`.

use super::*;

impl Machine {
    /// A bare type application can be a side of an equality. Parentheses may
    /// enclose that side; a call's arguments or an index start a separate operand.
    pub(super) fn is_equality_operand<'tokens, 'source>(
        &self,
        mut rest: Input<'tokens, 'source>,
    ) -> bool {
        let equality_follows = |input: Input<'_, '_>| {
            input.at_punctuation(PunctuationKind::EqualEqual)
                || input.at_punctuation(PunctuationKind::ExclamationEqual)
        };
        if equality_follows(rest) {
            return true;
        }
        if self.operators.len() > self.inline_op_base {
            return self.operators.last().is_some_and(|pending| {
                matches!(
                    pending.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                )
            });
        }
        match self.inline_parent {
            InlineParent::None => {}
            InlineParent::Isolated => return false,
            InlineParent::Group { outer_op_base } => {
                if rest.at_punctuation(PunctuationKind::RightParen) {
                    rest = rest
                        .take_punctuation(PunctuationKind::RightParen, ")")
                        .expect("group closer");
                }
                if equality_follows(rest) {
                    return true;
                }
                if self.operators.len() > outer_op_base {
                    return self.operators.last().is_some_and(|pending| {
                        matches!(
                            pending.operator,
                            BinaryOperator::Equal | BinaryOperator::NotEqual
                        )
                    });
                }
            }
        }
        for frame in self.frames.iter().rev() {
            if equality_follows(rest) {
                return true;
            }
            match frame {
                Frame::Expr { base, .. } if self.operators.len() > *base as usize => {
                    return self.operators.last().is_some_and(|pending| {
                        matches!(
                            pending.operator,
                            BinaryOperator::Equal | BinaryOperator::NotEqual
                        )
                    });
                }
                Frame::Group if rest.at_punctuation(PunctuationKind::RightParen) => {
                    rest = rest
                        .take_punctuation(PunctuationKind::RightParen, ")")
                        .expect("group closer");
                }
                Frame::Arguments(_)
                | Frame::IndexStart
                | Frame::IndexEnd { .. }
                | Frame::ArrayLiteral { .. }
                | Frame::StructLiteral
                | Frame::Match
                | Frame::DestructureField => return false,
                Frame::Expr { .. }
                | Frame::Unary { .. }
                | Frame::Suffixes { .. }
                | Frame::Group => {}
            }
        }
        equality_follows(rest)
    }

    pub(super) fn primary<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        let Some(first) = input.first_token() else {
            return Err(input.error_here("expected expression"));
        };
        match first.kind {
            tokens::TokenKind::Identifier => {
                let bytes = input.spelling(first).as_bytes();
                if matches!(
                    (bytes.len(), bytes.first().copied()),
                    (10, Some(b'z')) | (5, Some(b'u' | b's'))
                ) {
                    match input.spelling(first) {
                        "zero_value" => {
                            let after_name = input.take_contextual("zero_value")?;
                            if after_name.at_expression_arguments() {
                                let after_separator = after_name
                                    .take_punctuation(PunctuationKind::ColonColon, "::")?;
                                let after_less =
                                    after_separator.take_punctuation(PunctuationKind::Less, "<")?;
                                let (type_reference, rest) =
                                    parse_type_reference_handle(syntax_trees, after_less)?;
                                let rest = rest.take_punctuation(PunctuationKind::Greater, ">")?;
                                let rest =
                                    rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                                let rest =
                                    rest.take_punctuation(PunctuationKind::RightParen, ")")?;
                                return Ok(Step::Value(
                                    syntax_trees
                                        .expressions
                                        .insert(ExpressionNode::ZeroValue(type_reference)),
                                    rest,
                                ));
                            }
                        }
                        "utf16" if input.at_contextual_then_string("utf16") => {
                            let literal_start = input;
                            let input = input.take_contextual("utf16")?;
                            let (literal_text, input) = input.take_string()?;
                            let mut elements = HandleSpan::empty();
                            for unit in literal_text.encode_utf16() {
                                let value = IntegerLiteral::from_value(i64::from(unit));
                                let element = syntax_trees
                                    .expressions
                                    .insert(ExpressionNode::Integer(value));
                                elements.push_contiguous(
                                    syntax_trees.expressions.append_expression_handle(element),
                                );
                            }
                            let expression = spanned(
                                syntax_trees,
                                ExpressionNode::ArrayLiteral(elements),
                                literal_start.source_span_until(input),
                            );
                            return Ok(Step::Value(expression, input));
                        }
                        "spawn"
                            if context.allows_struct_literal()
                                && input
                                    .restarted_after_first()
                                    .at_punctuation(PunctuationKind::LeftBrace) =>
                        {
                            return Err(input.error_here(
                            "`spawn { ... }` has been removed; start a named machine via a task runtime (`runtime.start::<Worker::run>(...)`) and keep the returned `Task<T>`",
                        ));
                        }
                        _ => {}
                    }
                }
                self.primary_identifier_head(syntax_trees, input, input.source_span(first), context)
            }
            tokens::TokenKind::NumericLiteral(tokens::NumericLiteralKind::Integer(_)) => {
                let source_span = input.source_span(first);
                let (literal, input) = input.take_integer_literal()?;
                let expression =
                    spanned(syntax_trees, ExpressionNode::Integer(literal), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::NumericLiteral(tokens::NumericLiteralKind::Float(_)) => {
                let source_span = input.source_span(first);
                let (value, input) = input.take_float_text()?;
                let expression = spanned(syntax_trees, ExpressionNode::Float(value), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::StringLiteral => {
                let source_span = input.source_span(first);
                let (value, input) = input.take_string_bytes()?;
                let expression = spanned(syntax_trees, ExpressionNode::String(value), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::Keyword(keyword) => match keyword {
                KeywordKind::True => {
                    let source_span = input.source_span(first);
                    let input = input.take_keyword(KeywordKind::True, "true")?;
                    let expression =
                        spanned(syntax_trees, ExpressionNode::Boolean(true), source_span);
                    Ok(Step::Value(expression, input))
                }
                KeywordKind::False => {
                    let source_span = input.source_span(first);
                    let input = input.take_keyword(KeywordKind::False, "false")?;
                    let expression =
                        spanned(syntax_trees, ExpressionNode::Boolean(false), source_span);
                    Ok(Step::Value(expression, input))
                }
                KeywordKind::SelfValue => {
                    if context.allows_logical_subject() {
                        let source_span = input.source_span(first);
                        let input = input.take_keyword(KeywordKind::SelfValue, "self")?;
                        let member = syntax_trees
                            .expressions
                            .append_identifier_path_member(Identifier::new("self", source_span));
                        let expression = spanned(
                            syntax_trees,
                            ExpressionNode::Name {
                                members: HandleSpan::from_parts(member, 1),
                                application: None,
                            },
                            source_span,
                        );
                        return Ok(Step::Value(expression, input));
                    }
                    Err(input.error_here(
                        "implicit `self` is retired; name the explicit parameter or domain subject",
                    ))
                }
                KeywordKind::Match => {
                    let match_start_token = input.token_position();
                    let input = input.take_keyword(KeywordKind::Match, "match")?;
                    let subjectless = input.at_punctuation(PunctuationKind::LeftBrace);
                    let tuple = input.leading_paren_group_has_top_level_comma();
                    let state = MatchFrame {
                        match_start_token,
                        subject_base: self.pending_subjects.len(),
                        tuple,
                        pattern_base: self.pending_patterns.len(),
                        binding_base: self.pending_bindings.len(),
                        arm_base: self.pending_arms.len(),
                        arm_start_token: match_start_token,
                        phase: MatchPhase::Subject,
                    };
                    // `match { a > b -> a, _ -> b }`: no subject; each arm tests a
                    // condition over existing values (patterns.md, "Bare names in
                    // dispatch arms").
                    if subjectless {
                        let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                        return self.match_arms(syntax_trees, state, input);
                    }
                    let input = if tuple {
                        input.take_punctuation(PunctuationKind::LeftParen, "(")?
                    } else {
                        input
                    };
                    self.pending_matches.push(state);
                    self.frames.push(Frame::Match);
                    Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::NoStructLiteral),
                        input,
                    ))
                }
                _ if input.at_name_like() => self.primary_path_head(syntax_trees, input, context),
                KeywordKind::As
                | KeywordKind::CallingConvention
                | KeywordKind::Capability
                | KeywordKind::Contains
                | KeywordKind::Data
                | KeywordKind::Else
                | KeywordKind::Foreign
                | KeywordKind::Host
                | KeywordKind::If
                | KeywordKind::Let
                | KeywordKind::Library
                | KeywordKind::Loop
                | KeywordKind::Machine
                | KeywordKind::Owns
                | KeywordKind::Platform
                | KeywordKind::Public
                | KeywordKind::Return
                | KeywordKind::State
                | KeywordKind::Struct
                | KeywordKind::Target
                | KeywordKind::Transition
                | KeywordKind::Use
                | KeywordKind::When
                | KeywordKind::While => Err(input.error_here("expected expression")),
            },
            tokens::TokenKind::Punctuation(punctuation) => match punctuation {
                PunctuationKind::At
                    if context.allows_type_expression()
                        && starts_lifetime_reference_type(input) =>
                {
                    let reference_start = input;
                    let (reference, after_reference) =
                        parse_type_reference_handle(syntax_trees, input)?;
                    let expression = spanned(
                        syntax_trees,
                        ExpressionNode::TypeExpression(reference),
                        reference_start.source_span_until(after_reference),
                    );
                    Ok(Step::Value(expression, after_reference))
                }
                PunctuationKind::LeftParen => {
                    let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
                    self.frames.push(Frame::Group);
                    Ok(Step::Descend(Descent::Expression(context.grouped()), input))
                }
                PunctuationKind::LeftBracket => {
                    if context.allows_type_expression() && starts_fixed_array_type(input) {
                        let array_type_start = input;
                        let (type_reference, input) =
                            parse_type_reference_handle(syntax_trees, input)?;
                        let expression = syntax_trees
                            .expressions
                            .insert(ExpressionNode::TypeExpression(type_reference));
                        syntax_trees
                            .expressions
                            .set_source_span(expression, array_type_start.source_span_until(input));
                        return Ok(Step::Value(expression, input));
                    }
                    let byte_start = first.span.start;
                    let value_base = self.pending_values.len();
                    let input = input.after_raw_prefix(1);
                    if input.at_punctuation(PunctuationKind::RightBracket) {
                        return self.finish_array_literal(
                            syntax_trees,
                            byte_start,
                            value_base,
                            input,
                        );
                    }
                    self.frames.push(Frame::ArrayLiteral {
                        byte_start: byte_start as u32,
                        value_base: value_base as u32,
                    });
                    Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::Default),
                        input,
                    ))
                }
                PunctuationKind::Pipe => self.primary_path_head(syntax_trees, input, context),
                PunctuationKind::PlusWrapping
                | PunctuationKind::PlusSaturating
                | PunctuationKind::PlusTrapping
                | PunctuationKind::PlusEqual
                | PunctuationKind::Plus
                | PunctuationKind::MinusWrapping
                | PunctuationKind::MinusSaturating
                | PunctuationKind::MinusTrapping
                | PunctuationKind::Arrow
                | PunctuationKind::MinusEqual
                | PunctuationKind::Minus
                | PunctuationKind::AsteriskWrapping
                | PunctuationKind::AsteriskSaturating
                | PunctuationKind::AsteriskTrapping
                | PunctuationKind::AsteriskEqual
                | PunctuationKind::Asterisk
                | PunctuationKind::SlashWrapping
                | PunctuationKind::SlashSaturating
                | PunctuationKind::SlashTrapping
                | PunctuationKind::SlashEqual
                | PunctuationKind::Slash
                | PunctuationKind::PercentWrapping
                | PunctuationKind::PercentSaturating
                | PunctuationKind::PercentTrapping
                | PunctuationKind::PercentEqual
                | PunctuationKind::Percent
                | PunctuationKind::LessLessWrapping
                | PunctuationKind::LessLessSaturating
                | PunctuationKind::LessLessTrapping
                | PunctuationKind::LessLess
                | PunctuationKind::LessEqual
                | PunctuationKind::Less
                | PunctuationKind::ColonColon
                | PunctuationKind::Colon
                | PunctuationKind::DotDotEqual
                | PunctuationKind::DotDot
                | PunctuationKind::Dot
                | PunctuationKind::EqualEqual
                | PunctuationKind::Equal
                | PunctuationKind::ExclamationEqual
                | PunctuationKind::Exclamation
                | PunctuationKind::GreaterEqual
                | PunctuationKind::Greater
                | PunctuationKind::Backslash
                | PunctuationKind::Dollar
                | PunctuationKind::At
                | PunctuationKind::AndAnd
                | PunctuationKind::Ampersand
                | PunctuationKind::PipePipe
                | PunctuationKind::Apostrophe
                | PunctuationKind::Caret
                | PunctuationKind::Comma
                | PunctuationKind::Hash
                | PunctuationKind::LeftBrace
                | PunctuationKind::RightBrace
                | PunctuationKind::RightBracket
                | PunctuationKind::RightParen
                | PunctuationKind::Semicolon
                | PunctuationKind::Question
                | PunctuationKind::Tilde => Err(input.error_here("expected expression")),
            },
            tokens::TokenKind::Whitespace | tokens::TokenKind::Comment(_) => {
                Err(input.error_here("expected expression"))
            }
        }
    }

    /// Fast path for an identifier-headed primary operand: when the identifier is
    /// not followed by `::`, skip the multi-segment path and static-application
    /// probes completely and emit bare names and single-segment struct literals
    /// without leaking an identifier-path arena entry or allocating a joined string.
    #[inline]
    pub(super) fn primary_identifier_head<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        source_span: SourceSpan,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);

        let after_first = input.restarted_after_first();
        let next_code = after_first.first_compact_kind().map(|kind| kind.0);
        if next_code == Some(COLON_COLON)
            && (after_first.at_path_member() || after_first.at_expression_arguments())
        {
            return self.primary_path_head(syntax_trees, input, context);
        }
        let name = input.identifier_at(source_span);
        if context.allows_type_expression()
            && ((next_code == Some(LESS)
                && crate::token_input::delimiters::closing_angle(
                    after_first.compact_kinds(),
                    if context.allows_struct_literal() {
                        crate::token_input::delimiters::BraceRole::OperandGroup
                    } else {
                        crate::token_input::delimiters::BraceRole::BodyBoundary
                    },
                )
                .is_some())
                || (next_code == Some(CompactTokenKind::IDENTIFIER)
                    && after_first.first_spelling_bytes() == Some(b"in")))
            && let Some((type_reference, after_type)) = try_generic_type_operand(
                syntax_trees,
                input,
                !context.allows_struct_literal(),
                |after_type| self.is_equality_operand(after_type),
            )
        {
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::TypeExpression(type_reference),
                input.source_span_until(after_type),
            );
            return Ok(Step::Value(expression, after_type));
        }
        if context.allows_struct_literal() && next_code == Some(LEFT_BRACE) {
            return self.begin_struct_literal(
                syntax_trees,
                context,
                after_first,
                name,
                TypeReferenceHandle::invalid(),
            );
        }
        let member = syntax_trees.expressions.append_identifier_path_member(name);
        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Name {
                members: HandleSpan::from_parts(member, 1),
                application: None,
            },
            source_span,
        );
        Ok(Step::Value(expression, after_first))
    }

    pub(super) fn primary_path_head<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        let start = input;
        let after_application = start.after_uninvoked_application();
        let requirement = after_application.and_then(applied_requirement_member);
        if after_application.is_some()
            && !matches!(requirement, Some(RequirementHead::Called { .. }))
            && let Some((path, rest)) = try_uninvoked_application(syntax_trees, start, None)
        {
            if context.allows_struct_literal() && rest.at_punctuation(PunctuationKind::LeftBrace) {
                let constructor = path
                    .selected_name(syntax_trees)
                    .expect("a parsed constructor has a path");
                let application =
                    syntax_trees
                        .type_references
                        .insert(TypeReferenceNode::ConstructorCarrier(std::sync::Arc::new(
                            path,
                        )));
                return self.begin_struct_literal(
                    syntax_trees,
                    context,
                    rest,
                    constructor,
                    application,
                );
            }
            let mut members = HandleSpan::empty();
            for member in path.path.iter().cloned() {
                syntax_trees
                    .expressions
                    .append_identifier_path_member_to_span(&mut members, member);
            }
            let expression = syntax_trees.expressions.insert(ExpressionNode::Name {
                members,
                application: path.application,
            });
            syntax_trees
                .expressions
                .set_source_span(expression, start.source_span_until(rest));
            return Ok(Step::Value(expression, rest));
        }
        if let Some(RequirementHead::Called { separator }) = requirement
            && let Some((head, rest)) = try_applied_requirement_head(syntax_trees, start, separator)
        {
            let rest = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
            return self.begin_arguments(
                syntax_trees,
                ExpressionContext::Default,
                ArgumentsPurpose::AppliedRequirement {
                    receiver: head.receiver,
                    target: head.target,
                    machine_arguments: head.machine_arguments,
                },
                rest,
                start.current_source_span(),
            );
        }
        let (path, input) = parse_path_handle_span(input, |member| {
            syntax_trees
                .expressions
                .append_identifier_path_member(member)
        })?;

        if context.allows_type_expression()
            && ((input.at_punctuation(PunctuationKind::Less)
                && crate::token_input::delimiters::closing_angle(
                    input.compact_kinds(),
                    if context.allows_struct_literal() {
                        crate::token_input::delimiters::BraceRole::OperandGroup
                    } else {
                        crate::token_input::delimiters::BraceRole::BodyBoundary
                    },
                )
                .is_some())
                || input.at_contextual("in"))
            && let Some((type_reference, rest)) = try_generic_type_operand(
                syntax_trees,
                start,
                !context.allows_struct_literal(),
                |rest| self.is_equality_operand(rest),
            )
        {
            let expression = syntax_trees
                .expressions
                .insert(ExpressionNode::TypeExpression(type_reference));
            syntax_trees
                .expressions
                .set_source_span(expression, start.source_span_until(rest));
            return Ok(Step::Value(expression, rest));
        }

        if context.allows_struct_literal() && input.at_punctuation(PunctuationKind::LeftBrace) {
            let members = syntax_trees.expressions.identifier_path_members(path);
            let constructor = Identifier::from_path(syntax_trees, members);
            return self.begin_struct_literal(
                syntax_trees,
                context,
                input,
                constructor,
                TypeReferenceHandle::invalid(),
            );
        }

        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Name {
                members: path,
                application: None,
            },
            start.source_span_until(input),
        );
        Ok(Step::Value(expression, input))
    }

    pub(super) fn begin_struct_literal<'tokens, 'source>(
        &mut self,
        syntax: &mut SyntaxTrees,
        context: ExpressionContext,
        start: Input<'tokens, 'source>,
        constructor_name: Identifier,
        application_type: TypeReferenceHandle,
    ) -> StepResult<'tokens, 'source> {
        let input = start.take_punctuation(PunctuationKind::LeftBrace, "{")?;
        let frame = StructLiteralFrame {
            constructor_name,
            application_type,
            context: context.value(),
            field_base: self.pending_fields.len(),
        };
        self.struct_literal_fields(syntax, frame, input)
    }

    /// The next `name: value` field of a struct literal, or its closing `}`.
    pub(super) fn struct_literal_fields<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: StructLiteralFrame,
        mut input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let zero_omitted_fields = input.at_punctuation(PunctuationKind::DotDot);
        if zero_omitted_fields {
            input = input.after_raw_prefix(1);
            input = input.take_comma()?.unwrap_or(input);
            if !input.at_punctuation(PunctuationKind::RightBrace) {
                return Err(
                    input.error_here("field omission marker must be final and has no operand")
                );
            }
        } else if !input.at_punctuation(PunctuationKind::RightBrace) {
            const DOT_DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
            const RIGHT_BRACE: u8 =
                CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
            const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

            if self.inline_depth < MAX_INLINE_DEPTH {
                let field_context = frame.context.boolean();
                loop {
                    let (qualifier, name, rest) = input.take_field_name(FieldSite::Literal)?;
                    let value_start = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                    let value_depth = value_start.depth();
                    let mut cursor = value_start.deepen()?;
                    let field_index = self.pending_fields.len();
                    self.pending_fields.push(TableStructLiteralField {
                        qualifier,
                        name,
                        value: ExpressionHandle::invalid(),
                    });
                    let frame_base = self.frames.len();
                    let struct_base = self.pending_structs.len();
                    let prev_inline_parent = self.inline_parent;
                    let prev_inline_depth = self.inline_depth;
                    self.inline_parent = InlineParent::Isolated;
                    self.inline_depth = prev_inline_depth + 1;
                    let step = self.parse_expr_inline(
                        syntax_trees,
                        ExprMode::Full,
                        field_context,
                        0,
                        value_depth,
                        &mut cursor,
                    );
                    self.inline_parent = prev_inline_parent;
                    self.inline_depth = prev_inline_depth;
                    match step {
                        InlineStep::Value(field_value) => {
                            debug_assert_eq!(self.pending_fields.len(), field_index + 1);
                            self.pending_fields[field_index].value = field_value;
                            if cursor.first_compact_kind().map(|kind| kind.0) == Some(COMMA) {
                                cursor = cursor.after_raw_prefix(1);
                            }
                            let next_code = cursor.first_compact_kind().map(|kind| kind.0);
                            if next_code == Some(RIGHT_BRACE) {
                                input = cursor;
                                break;
                            }
                            if next_code == Some(DOT_DOT) {
                                return self.struct_literal_fields(syntax_trees, frame, cursor);
                            }
                            input = cursor;
                        }
                        InlineStep::Descend(descent) => {
                            self.pending_structs.insert(struct_base, frame);
                            self.insert_frame_at(frame_base, Frame::StructLiteral);
                            return Ok(Step::Descend(descent, cursor));
                        }
                        InlineStep::Error => return Err(self.take_error()),
                    }
                }
            } else {
                let (qualifier, name, rest) = input.take_field_name(FieldSite::Literal)?;
                let input = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                self.pending_fields.push(TableStructLiteralField {
                    qualifier,
                    name,
                    value: ExpressionHandle::invalid(),
                });
                let context = frame.context;
                self.pending_structs.push(frame);
                self.frames.push(Frame::StructLiteral);
                return Ok(Step::Descend(Descent::Expression(context), input));
            }
        }

        let closing = input.current_source_span();
        let mut source = frame.constructor_name.source_span();
        debug_assert_eq!(source.source_id, closing.source_id);
        source.span.end = closing.span.end;
        let fields = if self.pending_fields.len() == frame.field_base {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_struct_fields(self.pending_fields.drain(frame.field_base..))
        };
        let literal = TableStructLiteral {
            zero_omitted_fields,
            application_type: frame.application_type,
            constructor_name: frame.constructor_name,
            fields,
        };
        let expression = syntax_trees
            .expressions
            .insert_struct_literal_expression(literal, source);
        Ok(Step::Value(expression, input.after_raw_prefix(1)))
    }
}
