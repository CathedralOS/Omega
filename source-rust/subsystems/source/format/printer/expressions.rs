// `transition`/`match`, statement, expression, list, and brace formatting.

use super::super::rules::TrailingComma;
use super::{BlockKind, Printer};
use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind};

impl<'a> Printer<'a> {
    // --- `transition` / `match` ---------------------------------------------

    pub(super) fn starts_transition_or_match(
        &self,
        token_index: usize,
        end_token_index: usize,
    ) -> bool {
        token_index < end_token_index
            && matches!(
                self.tokens[token_index].kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            )
    }

    pub(super) fn format_transition_statement(
        &mut self,
        transition_start_index: usize,
        transition_limit_token_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);
        let first_token_after_expression = self.format_transition_expression(
            transition_start_index,
            transition_limit_token_index,
            indent,
        );
        if first_token_after_expression < transition_limit_token_index
            && self.tokens[first_token_after_expression].kind
                == TokenKind::Punctuation(PunctuationKind::Semicolon)
        {
            let mut comments_require_break_before_semicolon = false;
            if first_token_after_expression > transition_start_index
                && self.tokens[first_token_after_expression - 1].has_trailing_comment()
            {
                self.emit_trailing_comment(first_token_after_expression - 1);
                comments_require_break_before_semicolon = true;
            }
            if self.tokens[first_token_after_expression].has_leading_comments() {
                self.emit_leading_comments_and_blank_lines(
                    first_token_after_expression,
                    indent,
                    false,
                );
                comments_require_break_before_semicolon = true;
            }
            if comments_require_break_before_semicolon {
                self.start_line(indent);
            }
            self.emit_token_text(first_token_after_expression);
            self.emit_trailing_comment(first_token_after_expression);
            self.push_newline();
            first_token_after_expression + 1
        } else {
            if first_token_after_expression > transition_start_index {
                self.emit_trailing_comment(first_token_after_expression - 1);
            }
            self.push_newline();
            first_token_after_expression
        }
    }

    pub(super) fn format_transition_expression(
        &mut self,
        transition_start_index: usize,
        transition_limit_token_index: usize,
        indent: usize,
    ) -> usize {
        let Some(open_brace_index) = self.find_top_level_punctuation(
            transition_start_index + 1,
            transition_limit_token_index,
            PunctuationKind::LeftBrace,
        ) else {
            self.format_inline_tokens(transition_start_index, transition_limit_token_index, indent);
            return transition_limit_token_index;
        };
        let close_brace_index = self
            .find_matching_closing_delimiter(open_brace_index, transition_limit_token_index)
            .unwrap_or(transition_limit_token_index - 1);

        // Emit `transition` / `match` + optional scrutinee.
        self.emit_token_text(transition_start_index);
        if transition_start_index + 1 < open_brace_index {
            self.emit_token_gap(
                Some(transition_start_index),
                transition_start_index + 1,
                indent + self.rules.indent_width,
                false,
            );
            self.format_expression_token_range(
                transition_start_index + 1,
                open_brace_index,
                indent + self.rules.indent_width,
            );
        }

        self.emit_trailing_comment(open_brace_index - 1);
        self.emit_header_delimiter(
            open_brace_index,
            indent,
            self.rules.control_flow_brace_style,
            false,
        );

        if open_brace_index + 1 < close_brace_index {
            self.format_transition_arms(
                open_brace_index + 1,
                close_brace_index,
                indent + self.rules.indent_width,
            );
        }
        self.emit_leading_comments_and_blank_lines(
            close_brace_index,
            indent + self.rules.indent_width,
            false,
        );
        self.start_line(indent);
        self.emit_token_text(close_brace_index);
        // Caller owns `close_brace_index.trailing_comment`.
        close_brace_index + 1
    }

    pub(super) fn format_transition_arms(
        &mut self,
        first_arm_token_index: usize,
        arm_token_limit_index: usize,
        indent: usize,
    ) {
        // :ScratchStackRestore
        let first_scratch_arm_index = self.scratch_item_token_ranges.len();
        self.collect_transition_arm_ranges(first_arm_token_index, arm_token_limit_index);
        let scratch_arm_limit_index = self.scratch_item_token_ranges.len();
        for scratch_arm_index in first_scratch_arm_index..scratch_arm_limit_index {
            let (arm_start_token_index, arm_limit_token_index, following_comma_token_index) =
                self.scratch_item_token_ranges[scratch_arm_index];
            let is_last_arm = scratch_arm_index + 1 == scratch_arm_limit_index;
            self.emit_leading_comments_and_blank_lines(
                arm_start_token_index,
                indent,
                scratch_arm_index > first_scratch_arm_index,
            );
            self.start_line(indent);

            if let Some(arm_arrow_token_index) = self.find_top_level_punctuation(
                arm_start_token_index,
                arm_limit_token_index,
                PunctuationKind::Arrow,
            ) {
                self.format_inline_tokens(arm_start_token_index, arm_arrow_token_index, indent);
                let token_before_arrow_index = if arm_arrow_token_index > arm_start_token_index {
                    Some(arm_arrow_token_index - 1)
                } else {
                    None
                };
                self.emit_token_gap(
                    token_before_arrow_index,
                    arm_arrow_token_index,
                    indent,
                    arm_arrow_token_index == arm_start_token_index,
                );
                self.emit_token_text(arm_arrow_token_index);
                let arm_body_start_index = arm_arrow_token_index + 1;
                if arm_body_start_index < arm_limit_token_index {
                    let inline_arm_body_width_bytes =
                        self.measure_inline_byte_width(arm_body_start_index, arm_limit_token_index);
                    let arm_body_is_block = self.tokens[arm_body_start_index].kind
                        == TokenKind::Punctuation(PunctuationKind::LeftBrace);
                    let arm_body_requires_multiline_layout = self
                        .expression_requires_multiline_layout(
                            arm_body_start_index,
                            arm_limit_token_index,
                        );
                    let arrow_has_trailing_comment =
                        self.tokens[arm_arrow_token_index].has_trailing_comment();
                    let arm_body_has_leading_comments =
                        self.tokens[arm_body_start_index].has_leading_comments();
                    if arm_body_is_block
                        && !arrow_has_trailing_comment
                        && !arm_body_has_leading_comments
                    {
                        self.output.push(' ');
                        self.format_inline_brace_block(
                            arm_body_start_index,
                            arm_limit_token_index,
                            indent,
                        );
                    } else if !arm_body_is_block
                        && !arm_body_requires_multiline_layout
                        && !arrow_has_trailing_comment
                        && !arm_body_has_leading_comments
                        && self.output_byte_column() + 1 + inline_arm_body_width_bytes
                            <= self.rules.max_width
                    {
                        self.output.push(' ');
                        self.format_expression_token_range(
                            arm_body_start_index,
                            arm_limit_token_index,
                            indent + self.rules.indent_width,
                        );
                    } else {
                        self.emit_trailing_comment(arm_arrow_token_index);
                        self.emit_leading_comments_and_blank_lines(
                            arm_body_start_index,
                            indent + self.rules.indent_width,
                            false,
                        );
                        self.start_line(indent + self.rules.indent_width);
                        if arm_body_is_block {
                            self.format_inline_brace_block(
                                arm_body_start_index,
                                arm_limit_token_index,
                                indent + self.rules.indent_width,
                            );
                        } else {
                            self.format_expression_token_range(
                                arm_body_start_index,
                                arm_limit_token_index,
                                indent + self.rules.indent_width,
                            );
                        }
                    }
                } else {
                    self.emit_trailing_comment(arm_arrow_token_index);
                }
            } else {
                self.format_expression_token_range(
                    arm_start_token_index,
                    arm_limit_token_index,
                    indent,
                );
            }

            self.emit_list_item_comma_and_comments(
                arm_start_token_index,
                arm_limit_token_index,
                following_comma_token_index,
                is_last_arm,
                indent,
            );
            self.push_newline();
        }
        self.scratch_item_token_ranges
            .truncate(first_scratch_arm_index);
    }

    pub(super) fn format_inline_brace_block(
        &mut self,
        open_brace_index: usize,
        block_end_index: usize,
        indent: usize,
    ) {
        let close_brace_index = self
            .find_matching_closing_delimiter(open_brace_index, block_end_index)
            .unwrap_or(block_end_index - 1);
        self.emit_token_text(open_brace_index);
        // The closing token emits its own inline block comments. Only
        // line comments and standalone comments need the indented layout.
        if open_brace_index + 1 == close_brace_index
            && !self.tokens[open_brace_index].has_trailing_comment()
            && !self.tokens[close_brace_index].has_leading_comments()
        {
            self.emit_token_text(close_brace_index);
            return;
        }
        self.emit_trailing_comment(open_brace_index);
        self.push_newline();
        if open_brace_index + 1 < close_brace_index {
            self.format_block_items(
                open_brace_index + 1,
                close_brace_index,
                indent + self.rules.indent_width,
                BlockKind::MachineBody,
            );
        }
        self.emit_leading_comments_and_blank_lines(
            close_brace_index,
            indent + self.rules.indent_width,
            false,
        );
        self.start_line(indent);
        self.emit_token_text(close_brace_index);
    }

    // Assembly instructions include their semicolon when present. A final
    // instruction may end directly at the closing brace.
    pub(super) fn format_assembly_instruction(
        &mut self,
        instruction_start: usize,
        body_end: usize,
        indent: usize,
    ) -> usize {
        let instruction_end = self
            .find_top_level_punctuation(instruction_start, body_end, PunctuationKind::Semicolon)
            .map_or(body_end, |semicolon| semicolon + 1);
        self.start_line(indent);
        self.format_inline_tokens(instruction_start, instruction_end, indent);
        self.emit_trailing_comment(instruction_end - 1);
        self.push_newline();
        instruction_end
    }

    // --- Statements & expressions -------------------------------------------

    pub(super) fn format_statement(
        &mut self,
        start_token_index: usize,
        end_token_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);
        let (statement_end_index, optional_semicolon_index) =
            self.find_statement_boundary(start_token_index, end_token_index);
        self.format_expression_token_range(start_token_index, statement_end_index, indent);
        if let Some(semicolon_index) = optional_semicolon_index {
            let mut comments_require_break_before_semicolon = false;
            if statement_end_index > start_token_index
                && self.tokens[statement_end_index - 1].has_trailing_comment()
            {
                self.emit_trailing_comment(statement_end_index - 1);
                comments_require_break_before_semicolon = true;
            }
            if self.tokens[semicolon_index].has_leading_comments() {
                self.emit_leading_comments_and_blank_lines(semicolon_index, indent, false);
                comments_require_break_before_semicolon = true;
            }
            if comments_require_break_before_semicolon {
                self.start_line(indent);
            }
            self.emit_token_text(semicolon_index);
            self.emit_trailing_comment(semicolon_index);
            self.push_newline();
            semicolon_index + 1
        } else {
            if statement_end_index > start_token_index {
                self.emit_trailing_comment(statement_end_index - 1);
            }
            self.push_newline();
            statement_end_index
        }
    }

    pub(super) fn find_statement_boundary(
        &self,
        statement_start_token_index: usize,
        token_limit_index: usize,
    ) -> (usize, Option<usize>) {
        let mut scan_token_index = statement_start_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        while scan_token_index < token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            let is_top_level_token =
                parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0;
            if is_top_level_token {
                if token_kind == TokenKind::Punctuation(PunctuationKind::Semicolon) {
                    return (scan_token_index, Some(scan_token_index));
                }
                if scan_token_index > statement_start_token_index
                    && (self
                        .find_machine_declaration_keyword(scan_token_index, token_limit_index)
                        .is_some()
                        || self.is_declaration_with_block(scan_token_index, token_limit_index))
                {
                    return (scan_token_index, None);
                }
                if matches!(
                    token_kind,
                    TokenKind::Punctuation(
                        PunctuationKind::LeftParen
                            | PunctuationKind::LeftBracket
                            | PunctuationKind::LeftBrace
                    )
                ) {
                    let one_based_closing_token_index =
                        self.matching_delimiter_indexes[scan_token_index];
                    if one_based_closing_token_index != 0 {
                        let closing_token_index = (one_based_closing_token_index - 1) as usize;
                        if closing_token_index < token_limit_index {
                            scan_token_index = closing_token_index + 1;
                            continue;
                        }
                    }
                }
            }
            match token_kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => parenthesis_depth += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    parenthesis_depth = parenthesis_depth.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket_depth += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket_depth = bracket_depth.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace_depth += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace_depth = brace_depth.saturating_sub(1)
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => {}
            }
            scan_token_index += 1;
        }
        (token_limit_index, None)
    }

    pub(super) fn format_expression_token_range(
        &mut self,
        start_token_index: usize,
        end_token_index: usize,
        indent: usize,
    ) {
        if start_token_index >= end_token_index {
            return;
        }
        let mut token_index = start_token_index;
        let mut previous_token_index: Option<usize> = None;
        while token_index < end_token_index {
            let token = &self.tokens[token_index];
            if matches!(
                token.kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            ) && self
                .find_top_level_punctuation(
                    token_index + 1,
                    end_token_index,
                    PunctuationKind::LeftBrace,
                )
                .is_some()
            {
                self.emit_token_gap(
                    previous_token_index,
                    token_index,
                    indent,
                    token_index == start_token_index,
                );
                let after_transition_index =
                    self.format_transition_expression(token_index, end_token_index, indent);
                previous_token_index = Some(after_transition_index - 1);
                token_index = after_transition_index;
                continue;
            }

            // Format structured delimited lists (`[...]`, `{...}`, `(...)`) with width awareness.
            if token.kind == TokenKind::Punctuation(PunctuationKind::LeftBracket)
                && let Some(close_bracket_index) =
                    self.find_matching_closing_delimiter(token_index, end_token_index)
            {
                self.emit_token_gap(
                    previous_token_index,
                    token_index,
                    indent,
                    token_index == start_token_index,
                );
                self.format_bracket_list(token_index, close_bracket_index, indent);
                previous_token_index = Some(close_bracket_index);
                token_index = close_bracket_index + 1;
                continue;
            }

            if token.kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                && let Some(close_brace_index) =
                    self.find_matching_closing_delimiter(token_index, end_token_index)
            {
                self.emit_token_gap(
                    previous_token_index,
                    token_index,
                    indent,
                    token_index == start_token_index,
                );
                self.format_record_or_block_brace(token_index, close_brace_index, indent);
                previous_token_index = Some(close_brace_index);
                token_index = close_brace_index + 1;
                continue;
            }

            if token.kind == TokenKind::Punctuation(PunctuationKind::LeftParen)
                && let Some(close_paren_index) =
                    self.find_matching_closing_delimiter(token_index, end_token_index)
            {
                self.emit_token_gap(
                    previous_token_index,
                    token_index,
                    indent,
                    token_index == start_token_index,
                );
                self.format_parenthesized_expression(token_index, close_paren_index, indent);
                previous_token_index = Some(close_paren_index);
                token_index = close_paren_index + 1;
                continue;
            }

            // Break long chains (`chain_wrap_width`) before `.` if we're already past `chain_wrap_width`
            // on the current expression or if `output_byte_column()` would exceed `max_width`.
            if token.kind == TokenKind::Punctuation(PunctuationKind::Dot)
                && self.output_byte_column() > indent + self.rules.chain_wrap_width
                && token_index + 1 < end_token_index
                && self.tokens[token_index + 1].kind == TokenKind::Identifier
            {
                // Only break `.method(...)` call chains, not simple field reads `a.b`.
                let after_identifier_index = token_index + 2;
                let is_method_call = after_identifier_index < end_token_index
                    && matches!(
                        self.tokens[after_identifier_index].kind,
                        TokenKind::Punctuation(
                            PunctuationKind::LeftParen | PunctuationKind::ColonColon
                        )
                    );
                if is_method_call {
                    if let Some(previous_emitted_token_index) = previous_token_index {
                        self.emit_trailing_comment(previous_emitted_token_index);
                    }
                    if token_index > start_token_index {
                        self.emit_leading_comments_and_blank_lines(
                            token_index,
                            indent + self.rules.indent_width,
                            false,
                        );
                    }
                    self.start_line(indent + self.rules.indent_width);
                    self.emit_token_text(token_index);
                    previous_token_index = Some(token_index);
                    token_index += 1;
                    continue;
                }
            }

            // Break long binary expressions before `&&` / `||` when exceeding `max_width`.
            if token_index > start_token_index
                && matches!(
                    token.kind,
                    TokenKind::Punctuation(PunctuationKind::AndAnd | PunctuationKind::PipePipe)
                )
                && self.output_byte_column() > self.rules.max_width.saturating_sub(20)
            {
                if let Some(previous_emitted_token_index) = previous_token_index {
                    self.emit_trailing_comment(previous_emitted_token_index);
                }
                self.emit_leading_comments_and_blank_lines(
                    token_index,
                    indent + self.rules.indent_width,
                    false,
                );
                self.start_line(indent + self.rules.indent_width);
                self.emit_token_text(token_index);
                previous_token_index = Some(token_index);
                token_index += 1;
                continue;
            }

            self.emit_token_in_expression(
                token_index,
                previous_token_index,
                indent + self.rules.indent_width,
                token_index == start_token_index,
            );
            previous_token_index = Some(token_index);
            token_index += 1;
        }
    }

    pub(super) fn format_bracket_list(
        &mut self,
        open_bracket_index: usize,
        close_bracket_index: usize,
        indent: usize,
    ) {
        let first_item_range_index = self.scratch_item_token_ranges.len();
        self.collect_comma_separated_item_ranges(open_bracket_index + 1, close_bracket_index);
        let item_range_limit_index = self.scratch_item_token_ranges.len();
        let item_count = item_range_limit_index - first_item_range_index;
        let is_array_literal = item_count >= 2
            || (item_count == 1
                && self.scratch_item_token_ranges[first_item_range_index]
                    .2
                    .is_some());
        if !is_array_literal {
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            self.format_inline_tokens(open_bracket_index, close_bracket_index + 1, indent);
            return;
        }
        let inline_width_bytes =
            self.measure_inline_byte_width(open_bracket_index, close_bracket_index + 1);
        let has_internal_comments =
            self.token_range_has_internal_comments(open_bracket_index, close_bracket_index + 1);
        let has_multiline_items =
            self.expression_requires_multiline_layout(open_bracket_index + 1, close_bracket_index);
        if !has_internal_comments
            && !has_multiline_items
            && inline_width_bytes <= self.rules.array_width
            && self.output_byte_column() + inline_width_bytes <= self.rules.max_width
        {
            self.emit_token_text(open_bracket_index);
            for item_range_index in first_item_range_index..item_range_limit_index {
                let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                    self.scratch_item_token_ranges[item_range_index];
                if item_range_index > first_item_range_index {
                    self.output.push(' ');
                }
                self.format_inline_tokens(item_start_token_index, item_end_token_index, indent);
                if let Some(comma_index) = following_comma_token_index
                    && (item_range_index + 1 < item_range_limit_index
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(comma_index);
                }
            }
            self.emit_token_text(close_bracket_index);
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            return;
        }

        if !has_internal_comments
            && !has_multiline_items
            && self.items_are_scalar_literals(first_item_range_index, item_range_limit_index)
        {
            self.format_packed_array(
                open_bracket_index,
                close_bracket_index,
                first_item_range_index,
                item_range_limit_index,
                indent,
            );
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            return;
        }

        // Multiline vertical array literal.
        self.emit_token_text(open_bracket_index);
        self.emit_trailing_comment(open_bracket_index);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for item_range_index in first_item_range_index..item_range_limit_index {
            let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                self.scratch_item_token_ranges[item_range_index];
            let is_last_item = item_range_index + 1 == item_range_limit_index;
            self.emit_leading_comments_and_blank_lines(
                item_start_token_index,
                item_indent,
                item_range_index > first_item_range_index,
            );
            self.start_line(item_indent);
            self.format_expression_token_range(
                item_start_token_index,
                item_end_token_index,
                item_indent,
            );
            self.emit_list_item_comma_and_comments(
                item_start_token_index,
                item_end_token_index,
                following_comma_token_index,
                is_last_item,
                item_indent,
            );
            self.push_newline();
        }
        self.emit_leading_comments_and_blank_lines(close_bracket_index, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(close_bracket_index);
        self.scratch_item_token_ranges
            .truncate(first_item_range_index);
    }

    /// True when every item is one numeric or boolean literal, or `-` followed by one numeric literal.
    pub(super) fn items_are_scalar_literals(
        &self,
        first_item_range_index: usize,
        item_range_limit_index: usize,
    ) -> bool {
        self.scratch_item_token_ranges[first_item_range_index..item_range_limit_index]
            .iter()
            .all(|&(item_start_token_index, item_end_token_index, _)| {
                match &self.tokens[item_start_token_index..item_end_token_index] {
                    [literal] => matches!(
                        literal.kind,
                        TokenKind::NumericLiteral(_)
                            | TokenKind::Keyword(KeywordKind::True | KeywordKind::False)
                    ),
                    [sign, literal] => {
                        sign.kind == TokenKind::Punctuation(PunctuationKind::Minus)
                            && matches!(literal.kind, TokenKind::NumericLiteral(_))
                    }
                    _ => false,
                }
            })
    }

    /// Fills rows with comment-free scalar items, breaking before an item that would pass `max_width`.
    pub(super) fn format_packed_array(
        &mut self,
        open_bracket_index: usize,
        close_bracket_index: usize,
        first_item_range_index: usize,
        item_range_limit_index: usize,
        indent: usize,
    ) {
        let item_indent = indent + self.rules.indent_width;
        self.emit_token_text(open_bracket_index);
        self.push_newline();
        self.start_line(item_indent);
        for item_range_index in first_item_range_index..item_range_limit_index {
            let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                self.scratch_item_token_ranges[item_range_index];
            let is_last_item = item_range_index + 1 == item_range_limit_index;
            let emitted_comma_token_index = following_comma_token_index.filter(|_| {
                !is_last_item || !matches!(self.rules.trailing_comma, TrailingComma::Never)
            });
            if item_range_index > first_item_range_index {
                let item_width_bytes = self
                    .measure_inline_byte_width(item_start_token_index, item_end_token_index)
                    + usize::from(emitted_comma_token_index.is_some());
                if self.output_byte_column() + 1 + item_width_bytes > self.rules.max_width {
                    self.push_newline();
                    self.start_line(item_indent);
                } else {
                    self.output.push(' ');
                }
            }
            self.format_inline_tokens(item_start_token_index, item_end_token_index, item_indent);
            if let Some(comma_token_index) = emitted_comma_token_index {
                self.emit_token_text(comma_token_index);
            }
        }
        self.push_newline();
        self.start_line(indent);
        self.emit_token_text(close_bracket_index);
    }

    pub(super) fn format_record_or_block_brace(
        &mut self,
        open_brace_index: usize,
        close_brace_index: usize,
        indent: usize,
    ) {
        // Distinguish `{ stmt; ... }` statement block from `Type { field: val, ... }` record literal.
        let has_top_level_semicolon = self
            .find_top_level_punctuation(
                open_brace_index + 1,
                close_brace_index,
                PunctuationKind::Semicolon,
            )
            .is_some();
        if has_top_level_semicolon {
            self.format_inline_brace_block(open_brace_index, close_brace_index + 1, indent);
            return;
        }

        let first_item_range_index = self.scratch_item_token_ranges.len();
        self.collect_comma_separated_item_ranges(open_brace_index + 1, close_brace_index);
        let item_range_limit_index = self.scratch_item_token_ranges.len();
        if item_range_limit_index == first_item_range_index
            && !self.token_range_has_internal_comments(open_brace_index, close_brace_index + 1)
        {
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            self.emit_token_text(open_brace_index);
            self.emit_token_text(close_brace_index);
            return;
        }

        let inline_width_bytes =
            self.measure_inline_byte_width(open_brace_index, close_brace_index + 1);
        let has_internal_comments =
            self.token_range_has_internal_comments(open_brace_index, close_brace_index + 1);
        let has_multiline_items =
            self.expression_requires_multiline_layout(open_brace_index + 1, close_brace_index);
        if !has_internal_comments
            && !has_multiline_items
            && inline_width_bytes <= self.rules.array_width
            && self.output_byte_column() + inline_width_bytes <= self.rules.max_width
        {
            self.emit_token_text(open_brace_index);
            self.output.push(' ');
            for item_range_index in first_item_range_index..item_range_limit_index {
                let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                    self.scratch_item_token_ranges[item_range_index];
                if item_range_index > first_item_range_index {
                    self.output.push(' ');
                }
                self.format_inline_tokens(item_start_token_index, item_end_token_index, indent);
                if let Some(comma_index) = following_comma_token_index
                    && (item_range_index + 1 < item_range_limit_index
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(comma_index);
                }
            }
            self.output.push(' ');
            self.emit_token_text(close_brace_index);
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            return;
        }

        // Multiline vertical record literal.
        self.emit_token_text(open_brace_index);
        self.emit_trailing_comment(open_brace_index);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for item_range_index in first_item_range_index..item_range_limit_index {
            let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                self.scratch_item_token_ranges[item_range_index];
            let is_last_item = item_range_index + 1 == item_range_limit_index;
            self.emit_leading_comments_and_blank_lines(
                item_start_token_index,
                item_indent,
                item_range_index > first_item_range_index,
            );
            self.start_line(item_indent);
            self.format_expression_token_range(
                item_start_token_index,
                item_end_token_index,
                item_indent,
            );
            self.emit_list_item_comma_and_comments(
                item_start_token_index,
                item_end_token_index,
                following_comma_token_index,
                is_last_item,
                item_indent,
            );
            self.push_newline();
        }
        self.emit_leading_comments_and_blank_lines(close_brace_index, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(close_brace_index);
        self.scratch_item_token_ranges
            .truncate(first_item_range_index);
    }

    pub(super) fn format_parenthesized_expression(
        &mut self,
        open_paren_index: usize,
        close_paren_index: usize,
        indent: usize,
    ) {
        let first_item_range_index = self.scratch_item_token_ranges.len();
        self.collect_comma_separated_item_ranges(open_paren_index + 1, close_paren_index);
        let item_range_limit_index = self.scratch_item_token_ranges.len();
        let inline_width_bytes =
            self.measure_inline_byte_width(open_paren_index, close_paren_index + 1);
        let has_internal_comments =
            self.token_range_has_internal_comments(open_paren_index, close_paren_index + 1);
        let has_multiline_items =
            self.expression_requires_multiline_layout(open_paren_index + 1, close_paren_index);
        if !has_internal_comments
            && !has_multiline_items
            && self.output_byte_column() + inline_width_bytes <= self.rules.max_width
        {
            self.emit_token_text(open_paren_index);
            for item_range_index in first_item_range_index..item_range_limit_index {
                let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                    self.scratch_item_token_ranges[item_range_index];
                if item_range_index > first_item_range_index {
                    self.output.push(' ');
                }
                self.format_inline_tokens(item_start_token_index, item_end_token_index, indent);
                if let Some(comma_index) = following_comma_token_index
                    && (item_range_index + 1 < item_range_limit_index
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(comma_index);
                }
            }
            self.emit_token_text(close_paren_index);
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            return;
        }

        if item_range_limit_index - first_item_range_index <= 1
            && !has_internal_comments
            && !has_multiline_items
        {
            self.scratch_item_token_ranges
                .truncate(first_item_range_index);
            // Single parenthesized expression (like `((a + b))`) — keep compact.
            self.emit_token_text(open_paren_index);
            self.format_expression_token_range(open_paren_index + 1, close_paren_index, indent);
            self.emit_token_text(close_paren_index);
            return;
        }

        // Multiline vertical call arguments / tuple.
        self.emit_token_text(open_paren_index);
        self.emit_trailing_comment(open_paren_index);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for item_range_index in first_item_range_index..item_range_limit_index {
            let (item_start_token_index, item_end_token_index, following_comma_token_index) =
                self.scratch_item_token_ranges[item_range_index];
            let is_last_item = item_range_index + 1 == item_range_limit_index;
            self.emit_leading_comments_and_blank_lines(
                item_start_token_index,
                item_indent,
                item_range_index > first_item_range_index,
            );
            self.start_line(item_indent);
            self.format_expression_token_range(
                item_start_token_index,
                item_end_token_index,
                item_indent,
            );
            self.emit_list_item_comma_and_comments(
                item_start_token_index,
                item_end_token_index,
                following_comma_token_index,
                is_last_item,
                item_indent,
            );
            self.push_newline();
        }
        self.emit_leading_comments_and_blank_lines(close_paren_index, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(close_paren_index);
        self.scratch_item_token_ranges
            .truncate(first_item_range_index);
    }
}
