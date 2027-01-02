// `use`, `machine`, clause, parameter, and declaration-block formatting.

use super::super::rules::{BraceStyle, ParameterLayout, RedundantImportAlias, TrailingComma};
use super::{BlockKind, Printer};
use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind};

impl<'a> Printer<'a> {
    // --- `use ...;` ---------------------------------------------------------

    pub(super) fn is_use_item(&self, item_start_index: usize, end_token_index: usize) -> bool {
        item_start_index < end_token_index
            && self.tokens[item_start_index].kind == TokenKind::Keyword(KeywordKind::Use)
    }

    // @Volatile: must stay in sync with `verify::index_after_redundant_import_alias` and the
    // parser's implicit default alias rule in `parse_use_item`.
    pub(super) fn find_redundant_import_alias_keyword(
        &self,
        import_start_index: usize,
        import_limit_token_index: usize,
    ) -> Option<usize> {
        if !matches!(
            self.rules.redundant_import_alias,
            RedundantImportAlias::Strip
        ) || import_limit_token_index < import_start_index + 7
        {
            return None;
        }
        let semicolon_index = import_limit_token_index - 1;
        if self.tokens[semicolon_index].kind != TokenKind::Punctuation(PunctuationKind::Semicolon) {
            return None;
        }
        let alias_name_token_index = semicolon_index - 1;
        let alias_keyword_index = semicolon_index - 2;
        let filename_extension_token_index = semicolon_index - 3;
        let filename_dot_token_index = semicolon_index - 4;
        let filename_stem_token_index = semicolon_index - 5;
        if self.tokens[alias_name_token_index].kind != TokenKind::Identifier
            || self.tokens[alias_keyword_index].kind != TokenKind::Keyword(KeywordKind::As)
            || self.tokens[filename_extension_token_index].kind != TokenKind::Identifier
            || self.tokens[filename_extension_token_index].text != "omg"
            || self.tokens[filename_dot_token_index].kind
                != TokenKind::Punctuation(PunctuationKind::Dot)
            || self.tokens[filename_stem_token_index].kind != TokenKind::Identifier
        {
            return None;
        }
        // Only strip when `<stem>` is the entire final filename component (a
        // single identifier immediately after `use` or `/`), matching the
        // parser's implicit default alias rule in `parse_use_item`.
        if !matches!(
            self.tokens[filename_stem_token_index - 1].kind,
            TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
        ) {
            return None;
        }
        (self.tokens[filename_stem_token_index].text == self.tokens[alias_name_token_index].text)
            .then_some(alias_keyword_index)
    }

    pub(super) fn format_use_item(
        &mut self,
        import_start_index: usize,
        end_token_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);
        let semicolon_index = self.find_top_level_punctuation(
            import_start_index,
            end_token_index,
            PunctuationKind::Semicolon,
        );
        let import_limit_token_index = semicolon_index
            .map_or(end_token_index, |semicolon_token_index| {
                semicolon_token_index + 1
            });
        let redundant_alias_keyword_index =
            self.find_redundant_import_alias_keyword(import_start_index, import_limit_token_index);
        let mut previous_token_index: Option<usize> = None;
        let mut comments_require_continuation_line = false;
        for token_index in import_start_index..import_limit_token_index {
            let token = &self.tokens[token_index];
            let skip_redundant_alias_token =
                redundant_alias_keyword_index.is_some_and(|alias_keyword_index| {
                    token_index == alias_keyword_index || token_index == alias_keyword_index + 1
                });
            if token_index > import_start_index
                && self.tokens[token_index - 1].has_trailing_comment()
            {
                self.emit_trailing_comment(token_index - 1);
                comments_require_continuation_line = true;
            }
            if token_index > import_start_index && token.has_leading_comments() {
                self.emit_leading_comments_and_blank_lines(
                    token_index,
                    indent + self.rules.indent_width,
                    false,
                );
                comments_require_continuation_line = true;
            }
            if skip_redundant_alias_token {
                if token.has_inline_comments() {
                    if comments_require_continuation_line {
                        self.start_line(indent + self.rules.indent_width);
                        comments_require_continuation_line = false;
                    }
                    self.emit_inline_comments_before(token_index);
                }
                continue;
            }
            if token_index == import_start_index {
                self.emit_token_text(token_index);
            } else {
                if comments_require_continuation_line {
                    self.start_line(indent + self.rules.indent_width);
                    comments_require_continuation_line = false;
                } else if let Some(previous_emitted_token_index) = previous_token_index
                    && (token.kind == TokenKind::Keyword(KeywordKind::As)
                        || self.tokens[previous_emitted_token_index].kind
                            == TokenKind::Keyword(KeywordKind::Use)
                        || self.tokens[previous_emitted_token_index].kind
                            == TokenKind::Keyword(KeywordKind::As))
                {
                    self.output.push(' ');
                }
                self.emit_token_text(token_index);
            }
            previous_token_index = Some(token_index);
            if token_index + 1 == import_limit_token_index {
                self.emit_trailing_comment(token_index);
            }
        }
        self.push_newline();
        import_limit_token_index
    }

    // --- `machine` declarations ---------------------------------------------

    pub(super) fn find_machine_declaration_keyword(
        &self,
        declaration_start_index: usize,
        end_token_index: usize,
    ) -> Option<usize> {
        let mut token_index = declaration_start_index;
        if token_index < end_token_index
            && self.tokens[token_index].kind == TokenKind::Keyword(KeywordKind::Public)
        {
            token_index += 1;
        }
        if token_index < end_token_index && self.is_identifier_named(token_index, "boundary") {
            token_index += 1;
        }
        if token_index < end_token_index && self.is_identifier_named(token_index, "asm") {
            token_index += 1;
        }
        if token_index < end_token_index
            && self.tokens[token_index].kind == TokenKind::Keyword(KeywordKind::Machine)
        {
            // `machine(...)` without a name is a machine type expression, not a declaration.
            if token_index + 1 < end_token_index
                && self.tokens[token_index + 1].kind
                    != TokenKind::Punctuation(PunctuationKind::LeftParen)
            {
                return Some(token_index);
            }
        }
        None
    }

    pub(super) fn format_machine_declaration(
        &mut self,
        declaration_start_index: usize,
        machine_keyword_index: usize,
        end_token_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);

        // Emit modifiers (`public`, `boundary`, `asm`) + `machine`.
        let mut previous_token_index: Option<usize> = None;
        for token_index in declaration_start_index..=machine_keyword_index {
            self.emit_token_in_expression(
                token_index,
                previous_token_index,
                indent,
                token_index == declaration_start_index,
            );
            previous_token_index = Some(token_index);
        }

        // Find parameter list `(` or header end (`{` / `;`).
        let mut header_token_index = machine_keyword_index + 1;
        // Scan name, optional operator, path, and optional `<generics>` until `(` or clause or `{`/`;`.
        let first_token_after_name =
            self.scan_machine_name_and_generics(header_token_index, end_token_index);
        for token_index in header_token_index..first_token_after_name {
            self.emit_token_in_expression(token_index, previous_token_index, indent, false);
            previous_token_index = Some(token_index);
        }
        header_token_index = first_token_after_name;

        // Locate matching `(` ... `)` for parameters if present.
        let parameter_delimiter_indices = if header_token_index < end_token_index
            && self.tokens[header_token_index].kind
                == TokenKind::Punctuation(PunctuationKind::LeftParen)
        {
            self.find_matching_closing_delimiter(header_token_index, end_token_index)
                .map(|close| (header_token_index, close))
        } else {
            None
        };

        // Peek past params to check if a `-> ReturnType` immediately follows `)`.
        let after_parameters_index =
            parameter_delimiter_indices.map_or(header_token_index, |(_, close)| close + 1);
        let has_immediate_return_type = after_parameters_index < end_token_index
            && self.tokens[after_parameters_index].kind
                == TokenKind::Punctuation(PunctuationKind::Arrow);

        if let Some((open_paren_index, close_paren_index)) = parameter_delimiter_indices {
            if let Some(previous_index) = previous_token_index
                && (self.tokens[previous_index].has_trailing_comment()
                    || self.tokens[open_paren_index].has_leading_comments())
            {
                self.emit_token_gap(Some(previous_index), open_paren_index, indent, false);
            }
            self.format_machine_parameters(
                open_paren_index,
                close_paren_index,
                indent,
                has_immediate_return_type,
            );
            header_token_index = close_paren_index + 1;
        }

        let has_assembly_body_modifier = (declaration_start_index..machine_keyword_index)
            .any(|token_index| self.is_identifier_named(token_index, "asm"));
        let is_boundary_machine = (declaration_start_index..machine_keyword_index)
            .any(|token_index| self.is_identifier_named(token_index, "boundary"));

        // Locate the body `{`, equation `=`, or terminating `;`.
        // `asm machine` headers use `=` in `registers reg = value` clauses, not equation bodies.
        let body_or_semicolon_index = if has_assembly_body_modifier || is_boundary_machine {
            self.find_declaration_body_or_semicolon(header_token_index, end_token_index)
        } else {
            self.find_machine_header_end(header_token_index, end_token_index)
        };
        let header_limit_token_index = body_or_semicolon_index.unwrap_or(end_token_index);

        // Split `header_token_index..header_limit_token_index` into optional immediate `-> RetType` + clauses.
        let mut first_clause_token_index = header_token_index;
        if header_token_index < header_limit_token_index
            && self.tokens[header_token_index].kind
                == TokenKind::Punctuation(PunctuationKind::Arrow)
        {
            let return_type_end_index = self.scan_to_machine_clause_or_header_end(
                header_token_index + 1,
                header_limit_token_index,
            );
            self.emit_token_gap(
                header_token_index.checked_sub(1),
                header_token_index,
                indent,
                false,
            );
            self.emit_token_text(header_token_index);
            if header_token_index + 1 < return_type_end_index {
                self.emit_token_gap(
                    Some(header_token_index),
                    header_token_index + 1,
                    indent + self.rules.indent_width,
                    false,
                );
                self.format_inline_tokens(
                    header_token_index + 1,
                    return_type_end_index,
                    indent + self.rules.indent_width,
                );
            }
            first_clause_token_index = return_type_end_index;
        }

        // :ScratchStackRestore
        let first_scratch_clause_index = self.scratch_clause_token_ranges.len();
        self.collect_machine_clause_ranges(first_clause_token_index, header_limit_token_index);
        let has_clauses = self.emit_header_clauses(
            declaration_start_index..first_clause_token_index,
            first_scratch_clause_index,
            indent,
        );

        match body_or_semicolon_index {
            Some(equal_index)
                if self.tokens[equal_index].kind
                    == TokenKind::Punctuation(PunctuationKind::Equal) =>
            {
                let leading_comments = self.tokens[equal_index].has_leading_comments();
                if leading_comments {
                    self.emit_leading_comments_and_blank_lines(equal_index, indent, false);
                }
                if has_clauses
                    || leading_comments
                    || (equal_index > declaration_start_index
                        && self.tokens[equal_index - 1].has_trailing_comment())
                {
                    self.start_line(indent);
                } else {
                    self.output.push(' ');
                }
                self.emit_token_text(equal_index);
                let body_start = equal_index + 1;
                let (body_end_index, optional_semicolon_index) =
                    self.find_statement_boundary(body_start, end_token_index);
                if body_start < body_end_index {
                    self.emit_token_gap(
                        Some(equal_index),
                        body_start,
                        indent + self.rules.indent_width,
                        false,
                    );
                    self.format_expression_token_range(body_start, body_end_index, indent);
                }
                if let Some(semicolon_index) = optional_semicolon_index {
                    let mut comments_require_break_before_semicolon = false;
                    if body_end_index > body_start
                        && self.tokens[body_end_index - 1].has_trailing_comment()
                    {
                        self.emit_trailing_comment(body_end_index - 1);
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
                    if body_end_index > body_start {
                        self.emit_trailing_comment(body_end_index - 1);
                    }
                    self.push_newline();
                    body_end_index
                }
            }
            Some(semicolon_index)
                if self.tokens[semicolon_index].kind
                    == TokenKind::Punctuation(PunctuationKind::Semicolon) =>
            {
                self.emit_header_delimiter(
                    semicolon_index,
                    indent,
                    self.rules.machine_brace_style,
                    has_clauses,
                );
                semicolon_index + 1
            }
            Some(open_brace_index)
                if self.tokens[open_brace_index].kind
                    == TokenKind::Punctuation(PunctuationKind::LeftBrace) =>
            {
                let close_brace_index = self
                    .find_matching_closing_delimiter(open_brace_index, end_token_index)
                    .unwrap_or(end_token_index - 1);
                self.emit_header_delimiter(
                    open_brace_index,
                    indent,
                    self.rules.machine_brace_style,
                    has_clauses,
                );

                let body_kind = if has_assembly_body_modifier {
                    BlockKind::AssemblyBody
                } else {
                    BlockKind::MachineBody
                };
                if open_brace_index + 1 < close_brace_index {
                    self.format_block_items(
                        open_brace_index + 1,
                        close_brace_index,
                        indent + self.rules.indent_width,
                        body_kind,
                    );
                }
                self.emit_closing_delimiter(
                    close_brace_index,
                    indent + self.rules.indent_width,
                    indent,
                );
                self.emit_trailing_comment(close_brace_index);
                self.push_newline();
                close_brace_index + 1
            }
            _ => {
                self.push_newline();
                header_limit_token_index
            }
        }
    }

    // The prefix and each clause own their trailing comments. Both machine
    // and data declarations release their clause scratch before entering a body.
    pub(super) fn emit_header_clauses(
        &mut self,
        prefix: std::ops::Range<usize>,
        first_clause: usize,
        indent: usize,
    ) -> bool {
        let has_clauses = first_clause < self.scratch_clause_token_ranges.len();
        if let Some(last_token) = prefix.last() {
            self.emit_trailing_comment(last_token);
        }
        let clause_indent = indent + self.rules.clause_indent_width;
        for clause_index in first_clause..self.scratch_clause_token_ranges.len() {
            let (start, end) = self.scratch_clause_token_ranges[clause_index];
            self.emit_leading_comments_and_blank_lines(start, clause_indent, false);
            self.start_line(clause_indent);
            self.format_clause(start, end, clause_indent);
            if end > start {
                self.emit_trailing_comment(end - 1);
            }
        }
        self.scratch_clause_token_ranges.truncate(first_clause);
        has_clauses
    }

    pub(super) fn emit_header_delimiter(
        &mut self,
        delimiter: usize,
        indent: usize,
        brace_style: BraceStyle,
        has_clauses: bool,
    ) {
        let leading_comments = self.tokens[delimiter].has_leading_comments();
        if leading_comments {
            self.emit_leading_comments_and_blank_lines(delimiter, indent, false);
        }
        let is_brace =
            self.tokens[delimiter].kind == TokenKind::Punctuation(PunctuationKind::LeftBrace);
        let after_clause = is_brace && has_clauses && brace_style == BraceStyle::HybridByClauses;
        if after_clause || leading_comments || self.tokens[delimiter - 1].has_trailing_comment() {
            self.start_line(indent);
        } else if is_brace {
            self.output.push(' ');
        }
        self.emit_token_text(delimiter);
        self.emit_trailing_comment(delimiter);
        self.push_newline();
    }

    pub(super) fn emit_list_item_comma_and_comments(
        &mut self,
        item_start_token_index: usize,
        item_limit_token_index: usize,
        following_comma_index: Option<usize>,
        is_last_item: bool,
        preserve_trailing_comma: bool,
        indent: usize,
    ) {
        if let Some(comma_token_index) = following_comma_index {
            let keep_comma = !is_last_item
                || preserve_trailing_comma
                || !matches!(self.rules.trailing_comma, TrailingComma::Never);
            let item_has_trailing_comment = item_limit_token_index > item_start_token_index
                && self.tokens[item_limit_token_index - 1].has_trailing_comment();
            let comma_has_leading_comments = self.tokens[comma_token_index].has_leading_comments();
            if item_has_trailing_comment {
                self.emit_trailing_comment(item_limit_token_index - 1);
            }
            if comma_has_leading_comments {
                self.emit_leading_comments_and_blank_lines(comma_token_index, indent, false);
            }
            if keep_comma {
                if item_has_trailing_comment || comma_has_leading_comments {
                    self.start_line(indent);
                }
                self.emit_token_text(comma_token_index);
                self.emit_trailing_comment(comma_token_index);
            } else {
                let comma_has_inline_comments =
                    self.tokens[comma_token_index].has_inline_comments();
                let comma_has_trailing_comment =
                    self.tokens[comma_token_index].has_trailing_comment();
                if (item_has_trailing_comment || comma_has_leading_comments)
                    && (comma_has_inline_comments || comma_has_trailing_comment)
                {
                    self.start_line(indent);
                }
                self.emit_inline_comments_before(comma_token_index);
                self.emit_trailing_comment(comma_token_index);
            }
        } else if item_limit_token_index > item_start_token_index {
            self.emit_trailing_comment(item_limit_token_index - 1);
        }
    }

    pub(super) fn format_machine_parameters(
        &mut self,
        parameter_open_paren_index: usize,
        parameter_close_paren_index: usize,
        indent: usize,
        has_immediate_return_type: bool,
    ) {
        // :ScratchStackRestore
        let first_scratch_parameter_index = self.scratch_item_token_ranges.len();
        self.collect_comma_separated_item_ranges(
            parameter_open_paren_index + 1,
            parameter_close_paren_index,
        );
        let scratch_parameter_limit_index = self.scratch_item_token_ranges.len();
        let parameter_delimiters_have_comments = self.tokens[parameter_open_paren_index]
            .has_trailing_comment()
            || self.tokens[parameter_close_paren_index].has_leading_comments()
            || self.tokens[parameter_close_paren_index].has_inline_comments();

        if scratch_parameter_limit_index == first_scratch_parameter_index
            && !parameter_delimiters_have_comments
        {
            self.scratch_item_token_ranges
                .truncate(first_scratch_parameter_index);
            if has_immediate_return_type && self.rules.break_empty_parameters_before_return_type {
                self.emit_token_text(parameter_open_paren_index);
                self.push_newline();
                self.start_line(indent);
                self.emit_token_text(parameter_close_paren_index);
            } else {
                self.emit_token_text(parameter_open_paren_index);
                self.emit_token_text(parameter_close_paren_index);
            }
            return;
        }

        match self.rules.parameter_layout {
            ParameterLayout::Vertical => {
                self.emit_token_text(parameter_open_paren_index);
                self.emit_trailing_comment(parameter_open_paren_index);
                self.push_newline();
                let parameter_indent_columns = indent + self.rules.indent_width;
                for scratch_parameter_index in
                    first_scratch_parameter_index..scratch_parameter_limit_index
                {
                    let (
                        parameter_start_token_index,
                        parameter_limit_token_index,
                        following_comma_token_index,
                    ) = self.scratch_item_token_ranges[scratch_parameter_index];
                    let is_last_parameter =
                        scratch_parameter_index + 1 == scratch_parameter_limit_index;
                    self.emit_leading_comments_and_blank_lines(
                        parameter_start_token_index,
                        parameter_indent_columns,
                        scratch_parameter_index > first_scratch_parameter_index,
                    );
                    self.start_line(parameter_indent_columns);
                    self.format_inline_tokens(
                        parameter_start_token_index,
                        parameter_limit_token_index,
                        parameter_indent_columns,
                    );
                    self.emit_list_item_comma_and_comments(
                        parameter_start_token_index,
                        parameter_limit_token_index,
                        following_comma_token_index,
                        is_last_parameter,
                        false,
                        parameter_indent_columns,
                    );
                    self.push_newline();
                }
                self.emit_closing_delimiter(
                    parameter_close_paren_index,
                    parameter_indent_columns,
                    indent,
                );
            }
        }
        self.scratch_item_token_ranges
            .truncate(first_scratch_parameter_index);
    }

    pub(super) fn format_clause(
        &mut self,
        clause_start_token_index: usize,
        clause_limit_token_index: usize,
        indent: usize,
    ) {
        let inline_clause_width =
            self.measure_inline_byte_width(clause_start_token_index, clause_limit_token_index);
        let has_internal_comments = self
            .token_range_has_internal_comments(clause_start_token_index, clause_limit_token_index);
        if !has_internal_comments && indent + inline_clause_width <= self.rules.max_width {
            self.format_inline_tokens(clause_start_token_index, clause_limit_token_index, indent);
            return;
        }
        // Wrap long `requires` / `ensures` clauses cleanly before top-level `&&` / `||`.
        let continuation_indent = indent + self.rules.indent_width;
        let mut previous_token_index: Option<usize> = None;
        let mut token_index = clause_start_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        while token_index < clause_limit_token_index {
            let token_kind = self.tokens[token_index].kind;
            let is_top_level_token =
                parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0;
            if is_top_level_token
                && token_index > clause_start_token_index
                && matches!(
                    token_kind,
                    TokenKind::Punctuation(PunctuationKind::AndAnd | PunctuationKind::PipePipe)
                )
            {
                if let Some(previous_emitted_token_index) = previous_token_index {
                    self.emit_trailing_comment(previous_emitted_token_index);
                }
                self.emit_leading_comments_and_blank_lines(token_index, continuation_indent, false);
                self.start_line(continuation_indent);
                self.emit_token_text(token_index);
                previous_token_index = Some(token_index);
                token_index += 1;
                continue;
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
            self.emit_token_in_expression(
                token_index,
                previous_token_index,
                continuation_indent,
                token_index == clause_start_token_index,
            );
            previous_token_index = Some(token_index);
            token_index += 1;
        }
    }

    // --- `data` / `trait` / `satisfies` / `domain` / `state` / `namespace` --

    pub(super) fn is_declaration_with_block(
        &self,
        declaration_start_index: usize,
        item_limit_index: usize,
    ) -> bool {
        let mut declaration_keyword_index = declaration_start_index;
        if declaration_keyword_index < item_limit_index
            && self.tokens[declaration_keyword_index].kind
                == TokenKind::Keyword(KeywordKind::Public)
        {
            declaration_keyword_index += 1;
        }
        if declaration_keyword_index < item_limit_index
            && self.is_identifier_named(declaration_keyword_index, "boundary")
        {
            declaration_keyword_index += 1;
        }
        if declaration_keyword_index >= item_limit_index {
            return false;
        }
        // A later match brace does not turn an operand such as
        // state.length into a declaration. Check the head first.
        let kind = self.tokens[declaration_keyword_index].kind;
        let named_block = matches!(
            kind,
            TokenKind::Keyword(KeywordKind::Data | KeywordKind::State | KeywordKind::Struct)
        );
        let next_kind = self.tokens[..item_limit_index]
            .get(declaration_keyword_index + 1)
            .map(|token| token.kind);
        let has_name = matches!(
            next_kind,
            Some(TokenKind::Identifier | TokenKind::Keyword(_))
        );
        let generic_data = kind == TokenKind::Keyword(KeywordKind::Data)
            && next_kind == Some(TokenKind::Punctuation(PunctuationKind::Less));
        let is_declaration_keyword = (named_block && has_name)
            || generic_data
            || self.is_identifier_named(declaration_keyword_index, "trait")
            || self.is_identifier_named(declaration_keyword_index, "namespace")
            || self.is_identifier_named(declaration_keyword_index, "proof")
            || self.is_identifier_named(declaration_keyword_index, "lemma");

        let body_delimiter_index =
            self.find_declaration_body_or_semicolon(declaration_start_index, item_limit_index);
        let has_opening_brace = body_delimiter_index.is_some_and(|delimiter_index| {
            self.tokens[delimiter_index].kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
        });
        if is_declaration_keyword && has_opening_brace {
            // Exclude `data Foo = Bar { ... };` (alias to record literal) by checking no top-level `=` before `{`.
            let open_brace_index = body_delimiter_index.unwrap();
            return self
                .find_top_level_punctuation(
                    declaration_start_index,
                    open_brace_index,
                    PunctuationKind::Equal,
                )
                .is_none();
        }
        // Also recognize `public Impl satisfies Trait { ... }` conformances!
        if has_opening_brace {
            let open_brace_index = body_delimiter_index.unwrap();
            let has_satisfies_keyword = self.has_top_level_identifier(
                declaration_start_index,
                open_brace_index,
                "satisfies",
            );
            let has_top_level_equals = self
                .find_top_level_punctuation(
                    declaration_start_index,
                    open_brace_index,
                    PunctuationKind::Equal,
                )
                .is_some();
            if has_satisfies_keyword && !has_top_level_equals {
                return true;
            }
        }
        false
    }

    pub(super) fn format_declaration_block_item(
        &mut self,
        declaration_start_token_index: usize,
        item_token_limit_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);
        let Some(opening_brace_token_index) = self.find_declaration_body_or_semicolon(
            declaration_start_token_index,
            item_token_limit_index,
        ) else {
            return self.format_statement(
                declaration_start_token_index,
                item_token_limit_index,
                indent,
            );
        };
        let closing_brace_token_index = self
            .find_matching_closing_delimiter(opening_brace_token_index, item_token_limit_index)
            .unwrap_or(item_token_limit_index - 1);

        // Split header before `{` into head + optional clauses (`requires`, `ensures`, `access`).
        let header_prefix_limit_token_index = self.find_first_declaration_clause(
            declaration_start_token_index,
            opening_brace_token_index,
        );
        self.format_inline_tokens(
            declaration_start_token_index,
            header_prefix_limit_token_index,
            indent,
        );
        let first_scratch_clause_index = self.scratch_clause_token_ranges.len();
        self.collect_declaration_clause_ranges(
            header_prefix_limit_token_index,
            opening_brace_token_index,
        );
        let has_clauses = self.emit_header_clauses(
            declaration_start_token_index..header_prefix_limit_token_index,
            first_scratch_clause_index,
            indent,
        );

        // Empty marker declarations like `public data BootMemory {}` stay compact `{}`.
        let can_compact_empty_body = opening_brace_token_index + 1 == closing_brace_token_index
            && !self.tokens[opening_brace_token_index - 1].has_trailing_comment()
            && !self.tokens[opening_brace_token_index].has_trailing_comment()
            && !self.tokens[closing_brace_token_index].has_leading_comments()
            && !self.tokens[opening_brace_token_index].has_leading_comments()
            && !self.tokens[opening_brace_token_index].has_inline_comments()
            && !self.tokens[closing_brace_token_index].has_inline_comments();
        if can_compact_empty_body && !has_clauses {
            self.output.push(' ');
            self.emit_token_text(opening_brace_token_index);
            self.emit_token_text(closing_brace_token_index);
            self.emit_trailing_comment(closing_brace_token_index);
            self.push_newline();
            return closing_brace_token_index + 1;
        }

        self.emit_header_delimiter(
            opening_brace_token_index,
            indent,
            self.rules.declaration_brace_style,
            has_clauses,
        );

        if opening_brace_token_index + 1 < closing_brace_token_index {
            self.format_block_items(
                opening_brace_token_index + 1,
                closing_brace_token_index,
                indent + self.rules.indent_width,
                BlockKind::DeclarationBody,
            );
        }
        self.emit_closing_delimiter(
            closing_brace_token_index,
            indent + self.rules.indent_width,
            indent,
        );
        self.emit_trailing_comment(closing_brace_token_index);
        self.push_newline();
        closing_brace_token_index + 1
    }
}
