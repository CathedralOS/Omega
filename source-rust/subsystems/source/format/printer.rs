// Single-pass lossless printer that renders a `FormatterTokenStream` under `FormatRules` while preserving every comment.

use super::rules::{BraceStyle, FormatRules, ParameterLayout, RedundantImportAlias, TrailingComma};
use super::stream::{CodeToken, Comment, FormatterTokenStream};
use source_syntax::tokens::{CommentKind, KeywordKind, PunctuationKind, TokenKind};

pub(crate) fn print(formatter_tokens: &FormatterTokenStream<'_>, rules: &FormatRules) -> String {
    let (matching_delimiter_indexes, candidate_generic_less_indexes) =
        compute_matching_delimiter_indexes(&formatter_tokens.code_tokens);
    let matching_generic_bracket_indexes = compute_matching_generic_bracket_indexes(
        &formatter_tokens.code_tokens,
        &matching_delimiter_indexes,
        &candidate_generic_less_indexes,
    );
    let mut printer = Printer {
        formatter_tokens,
        tokens: &formatter_tokens.code_tokens,
        rules: *rules,
        output: String::with_capacity(
            formatter_tokens.source_byte_length + formatter_tokens.source_byte_length / 8,
        ),
        output_line_start_byte_offset: 0,
        matching_delimiter_indexes,
        matching_generic_bracket_indexes,
        scratch_item_token_ranges: Vec::with_capacity(64),
        scratch_clause_token_ranges: Vec::with_capacity(16),
    };
    printer.format_block_items(0, formatter_tokens.code_tokens.len(), 0, BlockKind::File);
    printer.emit_end_of_file_comments(formatter_tokens.end_of_file_leading_comments());
    printer.emit_end_of_file_comments(formatter_tokens.end_of_file_inline_comments());
    if !printer.output.is_empty() && !printer.output.ends_with('\n') {
        printer.output.push('\n');
    }
    printer.output
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockKind {
    File,
    MachineBody,
    DeclarationBody,
    AssemblyBody,
}

struct Printer<'a> {
    // Immutable inputs and formatting policy.
    formatter_tokens: &'a FormatterTokenStream<'a>,
    tokens: &'a [CodeToken<'a>],
    rules: FormatRules,

    // Output buffer state (width checks are byte-based from `output_line_start_byte_offset`).
    output: String,
    output_line_start_byte_offset: usize,

    // Precomputed O(1) partner tables (1-based indices; `0` = unmatched or not a delimiter).
    matching_delimiter_indexes: Vec<u32>, // `( )`, `[ ]`, `{ }` partners.
    matching_generic_bracket_indexes: Vec<u32>, // Generic `< >` partners; empty if no generic lists exist.

    // :ScratchStackRestore
    // Callers snapshot `len()` before pushing ranges into these shared stacks and `truncate`
    // back to that mark before returning, so nested recursive formatting reuses one backing
    // allocation without clobbering outer frames.
    scratch_item_token_ranges: Vec<(usize, usize, Option<usize>)>, // Comma lists and transition arms.
    scratch_clause_token_ranges: Vec<(usize, usize)>, // Machine and declaration header clauses.
}

impl<'a> Printer<'a> {
    #[inline]
    fn generic_bracket_partner(&self, token_index: usize) -> u32 {
        self.matching_generic_bracket_indexes
            .get(token_index)
            .copied()
            .unwrap_or(0)
    }

    fn output_byte_column(&self) -> usize {
        self.output.len() - self.output_line_start_byte_offset
    }

    // Trim trailing spaces before pushing `\n` so blank lines and flushed comments never leave
    // trailing whitespace.
    fn push_newline(&mut self) {
        let trimmed_len = self.output.trim_end_matches(' ').len();
        self.output.truncate(trimmed_len);
        self.output.push('\n');
        self.output_line_start_byte_offset = self.output.len();
    }

    fn push_indent(&mut self, mut indent: usize) {
        const SPACES: &str = "                                                                ";
        while indent >= SPACES.len() {
            self.output.push_str(SPACES);
            indent -= SPACES.len();
        }
        if indent > 0 {
            self.output.push_str(&SPACES[..indent]);
        }
    }

    fn start_line(&mut self, indent: usize) {
        if !self.output.is_empty() && !self.output.ends_with('\n') {
            self.push_newline();
        }
        self.push_indent(indent);
    }

    fn ensure_blank_line(&mut self) {
        if self.output.is_empty() || self.rules.max_blank_lines == 0 {
            return;
        }
        if !self.output.ends_with('\n') {
            self.push_newline();
        }
        if !self.output.ends_with("\n\n") {
            self.output.push('\n');
            self.output_line_start_byte_offset = self.output.len();
        }
    }

    fn emit_leading_comments_and_blank_lines(
        &mut self,
        token_index: usize,
        indent: usize,
        allow_leading_blank_line: bool,
    ) {
        let token = &self.tokens[token_index];
        let leading_comments = self.formatter_tokens.leading_comments(token_index);
        if !leading_comments.is_empty() {
            for (comment_index, comment) in leading_comments.iter().enumerate() {
                if (comment_index > 0 || allow_leading_blank_line) && comment.blank_line_before {
                    self.ensure_blank_line();
                }
                self.start_line(indent);
                self.output.push_str(comment.text);
                self.push_newline();
            }
            if token.blank_line_before() {
                self.ensure_blank_line();
            }
        } else if allow_leading_blank_line && token.blank_line_before() {
            self.ensure_blank_line();
        }
    }

    fn emit_inline_comments_before(&mut self, token_index: usize) {
        let inline_comments = self.formatter_tokens.inline_comments_before(token_index);
        for comment in inline_comments {
            if !self.output.is_empty() && !self.output.ends_with([' ', '\n', '(', '[']) {
                self.output.push(' ');
            }
            self.output.push_str(comment.text);
            self.output.push(' ');
        }
    }

    fn emit_trailing_comment(&mut self, token_index: usize) {
        if let Some(comment) = self.formatter_tokens.trailing_comment(token_index) {
            self.output.push(' ');
            self.output.push_str(comment.text);
        }
    }

    fn emit_end_of_file_comments(&mut self, end_of_file_comments: &[Comment<'a>]) {
        for comment in end_of_file_comments {
            if comment.blank_line_before {
                self.ensure_blank_line();
            } else if !self.output.is_empty() && !self.output.ends_with('\n') {
                self.push_newline();
            }
            self.output.push_str(comment.text);
            self.push_newline();
        }
    }

    /// Emit a single code token's raw text plus any inline comments before it.
    fn emit_token_text(&mut self, token_index: usize) {
        self.emit_inline_comments_before(token_index);
        self.output.push_str(self.tokens[token_index].text);
    }

    /// Emit any trailing comment on `previous_token_index`, any leading comments on `token_index`,
    /// or the appropriate inline spacing between them. Never drops a comment.
    fn emit_token_gap(
        &mut self,
        previous_token_index: Option<usize>,
        token_index: usize,
        indent: usize,
        is_first_token_in_span: bool,
    ) {
        let mut comments_require_line_break = false;
        if let Some(previous_comment_token_index) = previous_token_index
            && self.tokens[previous_comment_token_index].has_trailing_comment()
        {
            self.emit_trailing_comment(previous_comment_token_index);
            comments_require_line_break = true;
        }
        if !is_first_token_in_span && self.tokens[token_index].has_leading_comments() {
            self.emit_leading_comments_and_blank_lines(token_index, indent, false);
            comments_require_line_break = true;
        }
        if comments_require_line_break {
            self.start_line(indent);
        } else if let Some(previous_spacing_token_index) = previous_token_index
            && self.needs_space_between_tokens(previous_spacing_token_index, token_index)
        {
            self.output.push(' ');
        }
    }

    /// Emit a token inside a single-line span, flushing any trailing or leading
    /// comments safely onto their own line so no comment is ever lost.
    fn emit_token_in_expression(
        &mut self,
        token_index: usize,
        previous_token_index: Option<usize>,
        indent: usize,
        is_first_expression_token: bool,
    ) {
        self.emit_token_gap(
            previous_token_index,
            token_index,
            indent,
            is_first_expression_token,
        );
        self.emit_token_text(token_index);
    }

    // --- Block formatting ---------------------------------------------------

    fn format_block_items(
        &mut self,
        block_start_token_index: usize,
        block_token_limit_index: usize,
        indent: usize,
        block_kind: BlockKind,
    ) {
        match block_kind {
            BlockKind::AssemblyBody => {
                self.format_assembly_body(block_start_token_index, block_token_limit_index, indent);
                return;
            }
            BlockKind::File | BlockKind::MachineBody | BlockKind::DeclarationBody => {}
        }

        let mut item_start_token_index = block_start_token_index;
        let mut is_first_item = true;
        let mut previous_item_was_machine_declaration = false;
        while item_start_token_index < block_token_limit_index {
            let machine_keyword_token_index = self
                .find_machine_declaration_keyword(item_start_token_index, block_token_limit_index);
            if !is_first_item
                && (previous_item_was_machine_declaration || machine_keyword_token_index.is_some())
            {
                self.ensure_blank_line();
            }
            self.emit_leading_comments_and_blank_lines(
                item_start_token_index,
                indent,
                !is_first_item,
            );
            is_first_item = false;

            if self.is_use_item(item_start_token_index, block_token_limit_index) {
                item_start_token_index =
                    self.format_use_item(item_start_token_index, block_token_limit_index, indent);
                previous_item_was_machine_declaration = false;
            } else if let Some(machine_keyword_token_index) = machine_keyword_token_index {
                item_start_token_index = self.format_machine_declaration(
                    item_start_token_index,
                    machine_keyword_token_index,
                    block_token_limit_index,
                    indent,
                );
                previous_item_was_machine_declaration = true;
            } else if self
                .starts_transition_or_match(item_start_token_index, block_token_limit_index)
            {
                item_start_token_index = self.format_transition_statement(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                );
                previous_item_was_machine_declaration = false;
            } else if self.is_assembly_statement(item_start_token_index, block_token_limit_index) {
                item_start_token_index = self.format_assembly_statement(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                );
                previous_item_was_machine_declaration = false;
            } else if self
                .is_declaration_with_block(item_start_token_index, block_token_limit_index)
            {
                item_start_token_index = self.format_declaration_block_item(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                );
                previous_item_was_machine_declaration = false;
            } else {
                item_start_token_index =
                    self.format_statement(item_start_token_index, block_token_limit_index, indent);
                previous_item_was_machine_declaration = false;
            }
        }
    }

    // --- `use ...;` ---------------------------------------------------------

    fn is_use_item(&self, item_start_index: usize, end_token_index: usize) -> bool {
        item_start_index < end_token_index
            && self.tokens[item_start_index].kind == TokenKind::Keyword(KeywordKind::Use)
    }

    // @Volatile: must stay in sync with `verify::index_after_redundant_import_alias` and the
    // parser's implicit default alias rule in `parse_use_item`.
    fn find_redundant_import_alias_keyword(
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

    fn format_use_item(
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

    fn find_machine_declaration_keyword(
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

    fn format_machine_declaration(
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

        let mut last_header_token_index = previous_token_index;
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
            last_header_token_index = Some(close_paren_index);
            header_token_index = close_paren_index + 1;
        }

        // Locate the body `{` or terminating `;`.
        let body_or_semicolon_index =
            self.find_declaration_body_or_semicolon(header_token_index, end_token_index);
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
            self.emit_token_gap(last_header_token_index, header_token_index, indent, false);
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
                last_header_token_index = Some(return_type_end_index - 1);
            } else {
                last_header_token_index = Some(header_token_index);
            }
            first_clause_token_index = return_type_end_index;
        }

        // :ScratchStackRestore
        let first_scratch_clause_index = self.scratch_clause_token_ranges.len();
        self.collect_machine_clause_ranges(first_clause_token_index, header_limit_token_index);
        let scratch_clause_limit_index = self.scratch_clause_token_ranges.len();
        let has_clauses = scratch_clause_limit_index > first_scratch_clause_index;
        let mut last_clause_had_trailing_comment = false;
        if has_clauses {
            if let Some(header_token_index) = last_header_token_index {
                self.emit_trailing_comment(header_token_index);
            }
            last_header_token_index = None;
            for scratch_clause_index in first_scratch_clause_index..scratch_clause_limit_index {
                let (clause_start_token_index, clause_limit_token_index) =
                    self.scratch_clause_token_ranges[scratch_clause_index];
                self.emit_leading_comments_and_blank_lines(
                    clause_start_token_index,
                    indent + self.rules.clause_indent_width,
                    false,
                );
                self.start_line(indent + self.rules.clause_indent_width);
                self.format_clause(
                    clause_start_token_index,
                    clause_limit_token_index,
                    indent + self.rules.clause_indent_width,
                );
                if clause_limit_token_index > clause_start_token_index {
                    let clause_last_token_index = clause_limit_token_index - 1;
                    last_clause_had_trailing_comment =
                        self.tokens[clause_last_token_index].has_trailing_comment();
                    self.emit_trailing_comment(clause_last_token_index);
                } else {
                    last_clause_had_trailing_comment = false;
                }
            }
        }
        self.scratch_clause_token_ranges
            .truncate(first_scratch_clause_index);

        let has_assembly_body_modifier = (declaration_start_index..machine_keyword_index)
            .any(|token_index| self.is_identifier_named(token_index, "asm"));

        match body_or_semicolon_index {
            Some(semicolon_index)
                if self.tokens[semicolon_index].kind
                    == TokenKind::Punctuation(PunctuationKind::Semicolon) =>
            {
                let mut comments_require_delimiter_line_break = last_clause_had_trailing_comment;
                if let Some(header_token_index) = last_header_token_index
                    && self.tokens[header_token_index].has_trailing_comment()
                {
                    self.emit_trailing_comment(header_token_index);
                    comments_require_delimiter_line_break = true;
                }
                if self.tokens[semicolon_index].has_leading_comments() {
                    self.emit_leading_comments_and_blank_lines(semicolon_index, indent, false);
                    comments_require_delimiter_line_break = true;
                }
                if comments_require_delimiter_line_break {
                    self.start_line(indent);
                }
                self.emit_token_text(semicolon_index);
                self.emit_trailing_comment(semicolon_index);
                self.push_newline();
                semicolon_index + 1
            }
            Some(open_brace_index)
                if self.tokens[open_brace_index].kind
                    == TokenKind::Punctuation(PunctuationKind::LeftBrace) =>
            {
                let close_brace_index = self
                    .find_matching_closing_delimiter(open_brace_index, end_token_index)
                    .unwrap_or(end_token_index - 1);
                let mut comments_require_delimiter_line_break = last_clause_had_trailing_comment;
                if let Some(header_token_index) = last_header_token_index
                    && self.tokens[header_token_index].has_trailing_comment()
                {
                    self.emit_trailing_comment(header_token_index);
                    comments_require_delimiter_line_break = true;
                }
                if self.tokens[open_brace_index].has_leading_comments() {
                    self.emit_leading_comments_and_blank_lines(open_brace_index, indent, false);
                    comments_require_delimiter_line_break = true;
                }
                if comments_require_delimiter_line_break {
                    self.start_line(indent);
                    self.emit_token_text(open_brace_index);
                } else {
                    match self.rules.machine_brace_style {
                        BraceStyle::SameLine => {
                            self.output.push(' ');
                            self.emit_token_text(open_brace_index);
                        }
                    }
                }
                self.emit_trailing_comment(open_brace_index);
                self.push_newline();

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
                self.emit_leading_comments_and_blank_lines(
                    close_brace_index,
                    indent + self.rules.indent_width,
                    false,
                );
                self.start_line(indent);
                self.emit_token_text(close_brace_index);
                self.emit_trailing_comment(close_brace_index);
                self.push_newline();
                close_brace_index + 1
            }
            _ => {
                if let Some(header_token_index) = last_header_token_index {
                    self.emit_trailing_comment(header_token_index);
                }
                self.push_newline();
                header_limit_token_index
            }
        }
    }

    fn emit_list_item_comma_and_comments(
        &mut self,
        item_start_token_index: usize,
        item_limit_token_index: usize,
        following_comma_index: Option<usize>,
        is_last_item: bool,
        indent: usize,
    ) {
        if let Some(comma_token_index) = following_comma_index {
            let keep_comma =
                !is_last_item || !matches!(self.rules.trailing_comma, TrailingComma::Never);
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

    fn format_machine_parameters(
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
                        parameter_indent_columns,
                    );
                    self.push_newline();
                }
                self.emit_leading_comments_and_blank_lines(
                    parameter_close_paren_index,
                    parameter_indent_columns,
                    false,
                );
                self.start_line(indent);
                self.emit_token_text(parameter_close_paren_index);
            }
        }
        self.scratch_item_token_ranges
            .truncate(first_scratch_parameter_index);
    }

    fn format_clause(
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

    // --- `transition` / `match` ---------------------------------------------

    fn starts_transition_or_match(&self, token_index: usize, end_token_index: usize) -> bool {
        token_index < end_token_index
            && matches!(
                self.tokens[token_index].kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            )
    }

    fn format_transition_statement(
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

    fn format_transition_expression(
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

        // Control brace style (`SameLine`: `transition clicked {`).
        let mut comments_require_break_before_brace = false;
        let token_before_open_brace_index = open_brace_index - 1;
        if self.tokens[token_before_open_brace_index].has_trailing_comment() {
            self.emit_trailing_comment(token_before_open_brace_index);
            comments_require_break_before_brace = true;
        }
        if self.tokens[open_brace_index].has_leading_comments() {
            self.emit_leading_comments_and_blank_lines(open_brace_index, indent, false);
            comments_require_break_before_brace = true;
        }
        if comments_require_break_before_brace {
            self.start_line(indent);
            self.emit_token_text(open_brace_index);
        } else {
            match self.rules.control_flow_brace_style {
                BraceStyle::SameLine => {
                    self.output.push(' ');
                    self.emit_token_text(open_brace_index);
                }
            }
        }
        self.emit_trailing_comment(open_brace_index);
        self.push_newline();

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

    fn format_transition_arms(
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

    fn format_inline_brace_block(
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

    // --- `asm` blocks -------------------------------------------------------

    fn is_assembly_statement(&self, token_index: usize, end_token_index: usize) -> bool {
        token_index < end_token_index
            && self.is_identifier_named(token_index, "asm")
            && self
                .find_top_level_punctuation(
                    token_index + 1,
                    end_token_index,
                    PunctuationKind::LeftBrace,
                )
                .is_some()
    }

    fn format_assembly_statement(
        &mut self,
        statement_start_index: usize,
        statement_limit_index: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);
        let Some(open_brace_index) = self.find_top_level_punctuation(
            statement_start_index + 1,
            statement_limit_index,
            PunctuationKind::LeftBrace,
        ) else {
            return self.format_statement(statement_start_index, statement_limit_index, indent);
        };
        let close_brace_index = self
            .find_matching_closing_delimiter(open_brace_index, statement_limit_index)
            .unwrap_or(statement_limit_index - 1);
        self.format_inline_tokens(statement_start_index, open_brace_index, indent);
        self.emit_token_gap(Some(open_brace_index - 1), open_brace_index, indent, false);

        let inline_body_width =
            self.measure_inline_byte_width(open_brace_index + 1, close_brace_index);
        let has_assembly_comments =
            self.token_range_has_internal_comments(open_brace_index, close_brace_index + 1);
        let has_original_assembly_blank_line = open_brace_index < close_brace_index
            && self.tokens[open_brace_index + 1..=close_brace_index]
                .iter()
                .any(CodeToken::blank_line_before);

        if !has_assembly_comments
            && !has_original_assembly_blank_line
            && self.output_byte_column() + 4 + inline_body_width <= self.rules.max_width
        {
            self.emit_token_text(open_brace_index);
            if open_brace_index + 1 < close_brace_index {
                self.output.push(' ');
                self.format_inline_tokens(open_brace_index + 1, close_brace_index, indent);
                self.output.push(' ');
            }
            self.emit_token_text(close_brace_index);
        } else {
            self.emit_token_text(open_brace_index);
            self.emit_trailing_comment(open_brace_index);
            self.push_newline();
            self.format_assembly_body(
                open_brace_index + 1,
                close_brace_index,
                indent + self.rules.indent_width,
            );
            self.emit_leading_comments_and_blank_lines(
                close_brace_index,
                indent + self.rules.indent_width,
                false,
            );
            self.start_line(indent);
            self.emit_token_text(close_brace_index);
        }

        let mut after_statement_index = close_brace_index + 1;
        if after_statement_index < statement_limit_index
            && self.tokens[after_statement_index].kind
                == TokenKind::Punctuation(PunctuationKind::Semicolon)
        {
            let mut needs_line_break_before_semicolon = false;
            if self.tokens[close_brace_index].has_trailing_comment() {
                self.emit_trailing_comment(close_brace_index);
                needs_line_break_before_semicolon = true;
            }
            if self.tokens[after_statement_index].has_leading_comments() {
                self.emit_leading_comments_and_blank_lines(after_statement_index, indent, false);
                needs_line_break_before_semicolon = true;
            }
            if needs_line_break_before_semicolon {
                self.start_line(indent);
            }
            self.emit_token_text(after_statement_index);
            self.emit_trailing_comment(after_statement_index);
            after_statement_index += 1;
        } else {
            self.emit_trailing_comment(close_brace_index);
        }
        self.push_newline();
        after_statement_index
    }

    fn format_assembly_body(
        &mut self,
        body_start_index: usize,
        body_end_index: usize,
        indent: usize,
    ) {
        let mut instruction_start_index = body_start_index;
        let mut is_first_instruction = true;
        while instruction_start_index < body_end_index {
            self.emit_leading_comments_and_blank_lines(
                instruction_start_index,
                indent,
                !is_first_instruction,
            );
            is_first_instruction = false;
            self.start_line(indent);
            let semicolon_index = self.find_top_level_punctuation(
                instruction_start_index,
                body_end_index,
                PunctuationKind::Semicolon,
            );
            let instruction_end_index =
                semicolon_index.map_or(body_end_index, |semicolon_index| semicolon_index + 1);
            self.format_inline_tokens(instruction_start_index, instruction_end_index, indent);
            if instruction_end_index > instruction_start_index {
                self.emit_trailing_comment(instruction_end_index - 1);
            }
            self.push_newline();
            instruction_start_index = instruction_end_index;
        }
    }

    // --- `data` / `trait` / `satisfies` / `domain` / `state` / `namespace` --

    fn is_declaration_with_block(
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
        let is_declaration_keyword = matches!(
            self.tokens[declaration_keyword_index].kind,
            TokenKind::Keyword(KeywordKind::Data | KeywordKind::State | KeywordKind::Struct)
        ) || self
            .is_identifier_named(declaration_keyword_index, "trait")
            || self.is_identifier_named(declaration_keyword_index, "namespace")
            || self.is_identifier_named(declaration_keyword_index, "proposition")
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

    fn format_declaration_block_item(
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
        let scratch_clause_limit_index = self.scratch_clause_token_ranges.len();
        let has_clauses = scratch_clause_limit_index > first_scratch_clause_index;
        let mut header_has_trailing_comment = false;
        if header_prefix_limit_token_index > declaration_start_token_index
            && self.tokens[header_prefix_limit_token_index - 1].has_trailing_comment()
        {
            self.emit_trailing_comment(header_prefix_limit_token_index - 1);
            header_has_trailing_comment = true;
        }
        let mut last_clause_had_trailing_comment = false;
        for scratch_clause_range_index in first_scratch_clause_index..scratch_clause_limit_index {
            let (clause_start_token_index, clause_limit_token_index) =
                self.scratch_clause_token_ranges[scratch_clause_range_index];
            self.emit_leading_comments_and_blank_lines(
                clause_start_token_index,
                indent + self.rules.clause_indent_width,
                false,
            );
            self.start_line(indent + self.rules.clause_indent_width);
            self.format_clause(
                clause_start_token_index,
                clause_limit_token_index,
                indent + self.rules.clause_indent_width,
            );
            if clause_limit_token_index > clause_start_token_index {
                let clause_last_token_index = clause_limit_token_index - 1;
                last_clause_had_trailing_comment =
                    self.tokens[clause_last_token_index].has_trailing_comment();
                self.emit_trailing_comment(clause_last_token_index);
            } else {
                last_clause_had_trailing_comment = false;
            }
        }
        self.scratch_clause_token_ranges
            .truncate(first_scratch_clause_index);

        // Empty marker declarations like `public data BootMemory {}` stay compact `{}`.
        let can_compact_empty_body = opening_brace_token_index + 1 == closing_brace_token_index
            && !header_has_trailing_comment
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

        let mut break_before_opening_brace =
            (header_has_trailing_comment && !has_clauses) || last_clause_had_trailing_comment;
        if self.tokens[opening_brace_token_index].has_leading_comments() {
            self.emit_leading_comments_and_blank_lines(opening_brace_token_index, indent, false);
            break_before_opening_brace = true;
        }
        if break_before_opening_brace {
            self.start_line(indent);
            self.emit_token_text(opening_brace_token_index);
        } else {
            match self.rules.declaration_brace_style {
                BraceStyle::SameLine => {
                    self.output.push(' ');
                    self.emit_token_text(opening_brace_token_index);
                }
            }
        }
        self.emit_trailing_comment(opening_brace_token_index);
        self.push_newline();

        if opening_brace_token_index + 1 < closing_brace_token_index {
            self.format_block_items(
                opening_brace_token_index + 1,
                closing_brace_token_index,
                indent + self.rules.indent_width,
                BlockKind::DeclarationBody,
            );
        }
        self.emit_leading_comments_and_blank_lines(
            closing_brace_token_index,
            indent + self.rules.indent_width,
            false,
        );
        self.start_line(indent);
        self.emit_token_text(closing_brace_token_index);
        self.emit_trailing_comment(closing_brace_token_index);
        self.push_newline();
        closing_brace_token_index + 1
    }

    // --- Statements & expressions -------------------------------------------

    fn format_statement(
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

    fn find_statement_boundary(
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

    fn format_expression_token_range(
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

    fn format_bracket_list(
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

    fn format_record_or_block_brace(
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

    fn format_parenthesized_expression(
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

    fn format_inline_tokens(
        &mut self,
        start_token_index: usize,
        end_token_index: usize,
        indent: usize,
    ) {
        let mut previous_token_index: Option<usize> = None;
        for token_index in start_token_index..end_token_index {
            self.emit_token_in_expression(
                token_index,
                previous_token_index,
                indent,
                token_index == start_token_index,
            );
            previous_token_index = Some(token_index);
        }
    }

    // --- Spacing rules ------------------------------------------------------

    fn needs_space_between_tokens(
        &self,
        previous_token_index: usize,
        current_token_index: usize,
    ) -> bool {
        let previous_token = &self.tokens[previous_token_index];
        let current_token = &self.tokens[current_token_index];

        // Preserve touching `>>` (and touching `>>%`, `>>|`, `>>!`, `>>=`) so
        // Omega's right-shift join rule is never broken.
        if current_token.touches_previous_token()
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                current_token.kind,
                TokenKind::Punctuation(
                    PunctuationKind::Greater
                        | PunctuationKind::Equal
                        | PunctuationKind::Percent
                        | PunctuationKind::Pipe
                        | PunctuationKind::Exclamation
                )
            )
            && self.generic_bracket_partner(previous_token_index) == 0
        {
            return false;
        }

        // Never glue two punctuation tokens that did not originally touch if
        // their concatenation forms a longer lexeme or comment opener (e.g.
        // `-` + `|` -> `-|`, `+` + `|` -> `+|`, `/` + `*` -> `/*`), which would
        // re-lex differently and trip `verify.rs`.
        if !current_token.touches_previous_token()
            && punctuation_tokens_would_join(previous_token.kind, current_token.kind)
        {
            return true;
        }

        // Preserve module-qualified paths `|alias|::Item`.
        if previous_token.is_module_alias_part() && current_token.is_module_alias_part() {
            return false;
        }
        if previous_token.is_module_alias_part()
            && current_token.kind == TokenKind::Punctuation(PunctuationKind::ColonColon)
        {
            return false;
        }

        // Generic `<` and `>` glue tightly to their owner and contents.
        if self.generic_bracket_partner(previous_token_index) != 0
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Less)
        {
            return false;
        }
        if self.generic_bracket_partner(current_token_index) != 0 {
            if current_token.kind == TokenKind::Punctuation(PunctuationKind::Less) {
                return false;
            }
            if current_token.kind == TokenKind::Punctuation(PunctuationKind::Greater) {
                return false;
            }
        }
        if self.generic_bracket_partner(previous_token_index) != 0
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                current_token.kind,
                TokenKind::Punctuation(
                    PunctuationKind::LeftParen
                        | PunctuationKind::ColonColon
                        | PunctuationKind::Dot
                        | PunctuationKind::Comma
                        | PunctuationKind::Semicolon
                        | PunctuationKind::RightParen
                        | PunctuationKind::RightBracket
                        | PunctuationKind::Greater
                )
            )
        {
            return false;
        }

        // `{ .. }` pattern wildcard keeps spaces around `..`.
        if (previous_token.kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
            && current_token.kind == TokenKind::Punctuation(PunctuationKind::DotDot))
            || (previous_token.kind == TokenKind::Punctuation(PunctuationKind::DotDot)
                && current_token.kind == TokenKind::Punctuation(PunctuationKind::RightBrace))
        {
            return true;
        }

        // Never space after opening delimiters or before closing delimiters / punctuation.
        if matches!(
            previous_token.kind,
            TokenKind::Punctuation(
                PunctuationKind::LeftParen
                    | PunctuationKind::LeftBracket
                    | PunctuationKind::Dot
                    | PunctuationKind::DotDot
                    | PunctuationKind::DotDotEqual
                    | PunctuationKind::ColonColon
                    | PunctuationKind::At
                    | PunctuationKind::Dollar
                    | PunctuationKind::Apostrophe
                    | PunctuationKind::Tilde
                    | PunctuationKind::Exclamation
            )
        ) {
            return false;
        }
        if matches!(
            current_token.kind,
            TokenKind::Punctuation(
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::Comma
                    | PunctuationKind::Semicolon
                    | PunctuationKind::Colon
                    | PunctuationKind::ColonColon
                    | PunctuationKind::Dot
                    | PunctuationKind::DotDot
                    | PunctuationKind::DotDotEqual
                    | PunctuationKind::Question
            )
        ) {
            return false;
        }

        // Unary `-` (no space after `-` when unary, except `as - Domain`).
        if previous_token.kind == TokenKind::Punctuation(PunctuationKind::Minus)
            && self.is_unary_minus(previous_token_index)
        {
            return false;
        }

        // Call `f(...)`, index `a[i]`, or machine type `machine(...)`.
        if current_token.kind == TokenKind::Punctuation(PunctuationKind::LeftParen) {
            let attaches_without_space = match previous_token.kind {
                TokenKind::Identifier => !is_keyword_like_space_before_paren(previous_token.text),
                TokenKind::Keyword(KeywordKind::Machine) => true,
                TokenKind::Punctuation(
                    PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::Greater,
                ) => true,
                TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => false,
            };
            if attaches_without_space {
                return false;
            }
        }
        if current_token.kind == TokenKind::Punctuation(PunctuationKind::LeftBracket) {
            let attaches_without_space = match previous_token.kind {
                TokenKind::Identifier => {
                    // `data Foo [copy]`, `@'backing [Element]`, and keyword-like
                    // prefixes (`mutable [T]`) keep a space before `[`; `arr[i]` does not.
                    let previous_is_lifetime = previous_token_index > 0
                        && self.tokens[previous_token_index - 1].kind
                            == TokenKind::Punctuation(PunctuationKind::Apostrophe);
                    !(previous_is_lifetime
                        || self.is_attribute_bracket(current_token_index)
                        || is_keyword_like_space_before_bracket(previous_token.text))
                }
                TokenKind::Punctuation(
                    PunctuationKind::RightParen | PunctuationKind::RightBracket,
                ) => true,
                TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => false,
            };
            if attaches_without_space {
                return false;
            }
        }

        true
    }

    fn is_unary_minus(&self, minus_token_index: usize) -> bool {
        if minus_token_index == 0 {
            return true;
        }
        let preceding_token = &self.tokens[minus_token_index - 1];
        // `expr as - Domain` keeps a space around `-`.
        if preceding_token.kind == TokenKind::Keyword(KeywordKind::As) {
            return false;
        }
        match preceding_token.kind {
            TokenKind::Punctuation(preceding_punctuation) => !matches!(
                preceding_punctuation,
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::RightBrace
                    | PunctuationKind::Greater
            ),
            TokenKind::Keyword(preceding_keyword) => !matches!(
                preceding_keyword,
                KeywordKind::True | KeywordKind::False | KeywordKind::SelfValue
            ),
            TokenKind::Identifier => matches!(
                preceding_token.text,
                "requires" | "ensures" | "in" | "by" | "move" | "old"
            ),
            TokenKind::NumericLiteral(_) | TokenKind::StringLiteral => false,
            TokenKind::Whitespace | TokenKind::Comment(_) => true,
        }
    }

    fn is_attribute_bracket(&self, open_bracket_index: usize) -> bool {
        // `[copy]`, `[linear]`, `[erased]`, `[relevant]` after a declaration name/param.
        if open_bracket_index + 2 < self.tokens.len()
            && self.tokens[open_bracket_index + 2].kind
                == TokenKind::Punctuation(PunctuationKind::RightBracket)
            && self.tokens[open_bracket_index + 1].kind == TokenKind::Identifier
        {
            let attribute_name = self.tokens[open_bracket_index + 1].text;
            if matches!(attribute_name, "copy" | "linear" | "erased" | "relevant") {
                return true;
            }
        }
        false
    }

    // --- Scanning helpers ---------------------------------------------------

    fn is_identifier_named(&self, token_index: usize, identifier_name: &str) -> bool {
        self.tokens[token_index].kind == TokenKind::Identifier
            && self.tokens[token_index].text == identifier_name
    }

    #[inline]
    fn find_matching_closing_delimiter(
        &self,
        opening_delimiter_token_index: usize,
        token_limit_index: usize,
    ) -> Option<usize> {
        if !matches!(
            self.tokens[opening_delimiter_token_index].kind,
            TokenKind::Punctuation(
                PunctuationKind::LeftParen
                    | PunctuationKind::LeftBracket
                    | PunctuationKind::LeftBrace
            )
        ) {
            return None;
        }
        let one_based_closing_token_index =
            self.matching_delimiter_indexes[opening_delimiter_token_index];
        if one_based_closing_token_index != 0 {
            let closing_delimiter_token_index = (one_based_closing_token_index - 1) as usize;
            if closing_delimiter_token_index < token_limit_index {
                return Some(closing_delimiter_token_index);
            }
        }
        None
    }

    fn find_top_level_punctuation(
        &self,
        first_token_index: usize,
        token_limit_index: usize,
        punctuation_kind: PunctuationKind,
    ) -> Option<usize> {
        let mut scan_token_index = first_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        while scan_token_index < token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                if token_kind == TokenKind::Punctuation(punctuation_kind) {
                    return Some(scan_token_index);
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
        None
    }

    fn has_top_level_identifier(
        &self,
        first_token_index: usize,
        token_limit_index: usize,
        identifier_text: &str,
    ) -> bool {
        let mut scan_token_index = first_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        while scan_token_index < token_limit_index {
            let token = &self.tokens[scan_token_index];
            if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                if token.kind == TokenKind::Identifier && token.text == identifier_text {
                    return true;
                }
                if matches!(
                    token.kind,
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
            match token.kind {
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
        false
    }

    fn find_declaration_body_or_semicolon(
        &self,
        declaration_start_token_index: usize,
        item_token_limit_index: usize,
    ) -> Option<usize> {
        let mut scan_token_index = declaration_start_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        while scan_token_index < item_token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                if matches!(
                    token_kind,
                    TokenKind::Punctuation(PunctuationKind::LeftBrace | PunctuationKind::Semicolon)
                ) {
                    return Some(scan_token_index);
                }
                if matches!(
                    token_kind,
                    TokenKind::Punctuation(
                        PunctuationKind::LeftParen | PunctuationKind::LeftBracket
                    )
                ) {
                    let one_based_closing_token_index =
                        self.matching_delimiter_indexes[scan_token_index];
                    if one_based_closing_token_index != 0 {
                        let closing_token_index = (one_based_closing_token_index - 1) as usize;
                        if closing_token_index < item_token_limit_index {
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
        None
    }

    fn scan_machine_name_and_generics(
        &self,
        name_start_token_index: usize,
        declaration_limit_token_index: usize,
    ) -> usize {
        let mut scan_token_index = name_start_token_index;
        while scan_token_index < declaration_limit_token_index {
            match self.tokens[scan_token_index].kind {
                TokenKind::Punctuation(
                    PunctuationKind::LeftParen
                    | PunctuationKind::LeftBrace
                    | PunctuationKind::Semicolon
                    | PunctuationKind::Arrow,
                ) => break,
                TokenKind::Punctuation(PunctuationKind::Less) => {
                    let one_based_generic_close_token_index =
                        self.generic_bracket_partner(scan_token_index);
                    if one_based_generic_close_token_index != 0 {
                        scan_token_index = one_based_generic_close_token_index as usize;
                        continue;
                    }
                    scan_token_index += 1;
                }
                TokenKind::Identifier
                    if is_machine_clause_keyword(self.tokens[scan_token_index].text) =>
                {
                    break;
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => scan_token_index += 1,
            }
        }
        scan_token_index
    }

    fn scan_to_machine_clause_or_header_end(
        &self,
        scan_start_token_index: usize,
        header_token_limit_index: usize,
    ) -> usize {
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut generic_bracket_depth = 0usize;
        for scan_token_index in scan_start_token_index..header_token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0 && bracket_depth == 0 && generic_bracket_depth == 0 {
                if self.tokens[scan_token_index].kind == TokenKind::Identifier
                    && is_machine_clause_keyword(self.tokens[scan_token_index].text)
                {
                    return scan_token_index;
                }
                if token_kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                    || token_kind == TokenKind::Punctuation(PunctuationKind::Semicolon)
                {
                    return scan_token_index;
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
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth = generic_bracket_depth.saturating_sub(1)
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => {}
            }
        }
        header_token_limit_index
    }

    fn collect_machine_clause_ranges(
        &mut self,
        first_clause_token_index: usize,
        header_token_limit_index: usize,
    ) {
        if first_clause_token_index >= header_token_limit_index {
            return;
        }
        let mut clause_start_token_index = first_clause_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        let mut generic_bracket_depth = 0usize;
        for scan_token_index in (first_clause_token_index + 1)..header_token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0
                && bracket_depth == 0
                && brace_depth == 0
                && generic_bracket_depth == 0
            {
                let starts_header_clause = (token_kind == TokenKind::Identifier
                    && is_machine_clause_keyword(self.tokens[scan_token_index].text)
                    && !(self.tokens[scan_token_index].text == "satisfies"
                        && scan_token_index > first_clause_token_index
                        && self.tokens[scan_token_index - 1].kind == TokenKind::Identifier))
                    || token_kind == TokenKind::Punctuation(PunctuationKind::Arrow);
                if starts_header_clause {
                    // Don't split on `->` inside `terminates by x -> Nat::Descending`.
                    let is_termination_order_arrow = self.tokens[clause_start_token_index].text
                        == "terminates"
                        && token_kind == TokenKind::Punctuation(PunctuationKind::Arrow);
                    // Don't split on `reaches` inside a machine-type parameter.
                    if !is_termination_order_arrow {
                        self.scratch_clause_token_ranges
                            .push((clause_start_token_index, scan_token_index));
                        clause_start_token_index = scan_token_index;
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
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth = generic_bracket_depth.saturating_sub(1)
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => {}
            }
        }
        if clause_start_token_index < header_token_limit_index {
            self.scratch_clause_token_ranges
                .push((clause_start_token_index, header_token_limit_index));
        }
    }

    fn find_first_declaration_clause(
        &self,
        declaration_start_index: usize,
        header_limit_index: usize,
    ) -> usize {
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut generic_depth = 0usize;
        for token_index in declaration_start_index..header_limit_index {
            let token_kind = self.tokens[token_index].kind;
            if parenthesis_depth == 0
                && bracket_depth == 0
                && generic_depth == 0
                && token_kind == TokenKind::Identifier
                && matches!(
                    self.tokens[token_index].text,
                    "requires" | "ensures" | "access"
                )
            {
                return token_index;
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
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_bracket_partner(token_index) != 0 =>
                {
                    generic_depth += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_bracket_partner(token_index) != 0 =>
                {
                    generic_depth = generic_depth.saturating_sub(1)
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => {}
            }
        }
        header_limit_index
    }

    fn collect_declaration_clause_ranges(
        &mut self,
        first_clause_token_index: usize,
        header_token_limit_index: usize,
    ) {
        if first_clause_token_index >= header_token_limit_index {
            return;
        }
        let mut clause_start_token_index = first_clause_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut generic_bracket_depth = 0usize;
        for scan_token_index in (first_clause_token_index + 1)..header_token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0
                && bracket_depth == 0
                && generic_bracket_depth == 0
                && token_kind == TokenKind::Identifier
                && matches!(
                    self.tokens[scan_token_index].text,
                    "requires" | "ensures" | "access"
                )
            {
                self.scratch_clause_token_ranges
                    .push((clause_start_token_index, scan_token_index));
                clause_start_token_index = scan_token_index;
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
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_bracket_depth = generic_bracket_depth.saturating_sub(1)
                }
                TokenKind::Identifier
                | TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => {}
            }
        }
        if clause_start_token_index < header_token_limit_index {
            self.scratch_clause_token_ranges
                .push((clause_start_token_index, header_token_limit_index));
        }
    }

    /// Store each item token range and optional comma index in `scratch_item_token_ranges`.
    fn collect_comma_separated_item_ranges(
        &mut self,
        list_start_token_index: usize,
        list_limit_token_index: usize,
    ) {
        if list_start_token_index >= list_limit_token_index {
            return;
        }
        let mut item_start_token_index = list_start_token_index;
        let mut scan_token_index = list_start_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        let mut generic_depth = 0usize;
        while scan_token_index < list_limit_token_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0
                && bracket_depth == 0
                && brace_depth == 0
                && generic_depth == 0
            {
                if token_kind == TokenKind::Punctuation(PunctuationKind::Comma) {
                    if item_start_token_index < scan_token_index {
                        self.scratch_item_token_ranges.push((
                            item_start_token_index,
                            scan_token_index,
                            Some(scan_token_index),
                        ));
                    }
                    item_start_token_index = scan_token_index + 1;
                    scan_token_index += 1;
                    continue;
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
                        let closing_delimiter_token_index =
                            (one_based_closing_token_index - 1) as usize;
                        if closing_delimiter_token_index < list_limit_token_index {
                            scan_token_index = closing_delimiter_token_index + 1;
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
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_depth += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_bracket_partner(scan_token_index) != 0 =>
                {
                    generic_depth = generic_depth.saturating_sub(1)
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
        if item_start_token_index < list_limit_token_index {
            self.scratch_item_token_ranges.push((
                item_start_token_index,
                list_limit_token_index,
                None,
            ));
        }
    }

    fn collect_transition_arm_ranges(
        &mut self,
        arms_start_token_index: usize,
        arms_limit_token_index: usize,
    ) {
        let mut arm_start_token_index = arms_start_token_index;
        while arm_start_token_index < arms_limit_token_index {
            let Some(arm_arrow_token_index) = self.find_top_level_punctuation(
                arm_start_token_index,
                arms_limit_token_index,
                PunctuationKind::Arrow,
            ) else {
                self.scratch_item_token_ranges.push((
                    arm_start_token_index,
                    arms_limit_token_index,
                    None,
                ));
                break;
            };
            // Check if RHS begins directly with `{ ... }`.
            if arm_arrow_token_index + 1 < arms_limit_token_index
                && self.tokens[arm_arrow_token_index + 1].kind
                    == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                && let Some(closing_brace_token_index) = self.find_matching_closing_delimiter(
                    arm_arrow_token_index + 1,
                    arms_limit_token_index,
                )
            {
                if closing_brace_token_index + 1 < arms_limit_token_index
                    && self.tokens[closing_brace_token_index + 1].kind
                        == TokenKind::Punctuation(PunctuationKind::Comma)
                {
                    self.scratch_item_token_ranges.push((
                        arm_start_token_index,
                        closing_brace_token_index + 1,
                        Some(closing_brace_token_index + 1),
                    ));
                    arm_start_token_index = closing_brace_token_index + 2;
                } else {
                    self.scratch_item_token_ranges.push((
                        arm_start_token_index,
                        closing_brace_token_index + 1,
                        None,
                    ));
                    arm_start_token_index = closing_brace_token_index + 1;
                }
                continue;
            }
            // Otherwise scan for top-level `,`.
            if let Some(arm_separator_token_index) = self.find_top_level_punctuation(
                arm_arrow_token_index + 1,
                arms_limit_token_index,
                PunctuationKind::Comma,
            ) {
                self.scratch_item_token_ranges.push((
                    arm_start_token_index,
                    arm_separator_token_index,
                    Some(arm_separator_token_index),
                ));
                arm_start_token_index = arm_separator_token_index + 1;
            } else {
                self.scratch_item_token_ranges.push((
                    arm_start_token_index,
                    arms_limit_token_index,
                    None,
                ));
                break;
            }
        }
    }

    fn measure_inline_byte_width(
        &self,
        first_token_index: usize,
        token_limit_index: usize,
    ) -> usize {
        if first_token_index >= token_limit_index {
            return 0;
        }
        let mut inline_width_bytes = 0usize;
        for measured_token_index in first_token_index..token_limit_index {
            if measured_token_index > first_token_index
                && self.needs_space_between_tokens(measured_token_index - 1, measured_token_index)
            {
                inline_width_bytes += 1;
            }
            for inline_comment in self
                .formatter_tokens
                .inline_comments_before(measured_token_index)
            {
                inline_width_bytes += inline_comment.text.len() + 2;
            }
            inline_width_bytes += self.tokens[measured_token_index].text.len();
        }
        inline_width_bytes
    }

    fn token_range_has_internal_comments(
        &self,
        range_start_token_index: usize,
        range_limit_token_index: usize,
    ) -> bool {
        let clamped_limit = range_limit_token_index.min(self.tokens.len());
        if range_start_token_index >= clamped_limit {
            return false;
        }
        for (offset, token) in self.tokens[range_start_token_index..clamped_limit]
            .iter()
            .enumerate()
        {
            let token_index = range_start_token_index + offset;
            if offset > 0 && (token.has_leading_comments() || token.has_inline_comments()) {
                return true;
            }
            if token_index + 1 < range_limit_token_index && token.has_trailing_comment() {
                return true;
            }
        }
        false
    }

    fn expression_requires_multiline_layout(
        &self,
        expression_start_token_index: usize,
        expression_limit_token_index: usize,
    ) -> bool {
        let clamped_limit = expression_limit_token_index.min(self.tokens.len());
        if expression_start_token_index >= clamped_limit {
            return false;
        }
        for (offset, token) in self.tokens[expression_start_token_index..clamped_limit]
            .iter()
            .enumerate()
        {
            let token_index = expression_start_token_index + offset;
            if matches!(
                token.kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            ) {
                return true;
            }
            if offset > 0 && token.has_leading_comments() {
                return true;
            }
            if let Some(comment) = self.formatter_tokens.trailing_comment(token_index)
                && comment.kind == CommentKind::Line
                && token_index + 1 < expression_limit_token_index
            {
                return true;
            }
        }
        false
    }
}

#[inline]
fn punctuation_tokens_would_join(
    previous_token_kind: TokenKind,
    current_token_kind: TokenKind,
) -> bool {
    let (TokenKind::Punctuation(previous_punctuation), TokenKind::Punctuation(current_punctuation)) =
        (previous_token_kind, current_token_kind)
    else {
        return false;
    };
    let current_punctuation_first_byte = current_punctuation.lexeme().as_bytes()[0];
    match previous_punctuation {
        PunctuationKind::Plus | PunctuationKind::Asterisk | PunctuationKind::Percent => {
            matches!(current_punctuation_first_byte, b'%' | b'|' | b'!' | b'=')
        }
        PunctuationKind::Minus => matches!(
            current_punctuation_first_byte,
            b'%' | b'|' | b'!' | b'>' | b'='
        ),
        PunctuationKind::Slash => {
            matches!(
                current_punctuation_first_byte,
                b'%' | b'|' | b'!' | b'=' | b'/' | b'*'
            )
        }
        PunctuationKind::Less => matches!(current_punctuation_first_byte, b'<' | b'='),
        PunctuationKind::LessLess => matches!(current_punctuation_first_byte, b'%' | b'|' | b'!'),
        PunctuationKind::Colon => current_punctuation_first_byte == b':',
        PunctuationKind::Dot => current_punctuation_first_byte == b'.',
        PunctuationKind::DotDot
        | PunctuationKind::Equal
        | PunctuationKind::Exclamation
        | PunctuationKind::Greater => current_punctuation_first_byte == b'=',
        PunctuationKind::Ampersand => current_punctuation_first_byte == b'&',
        PunctuationKind::Pipe => current_punctuation_first_byte == b'|',
        PunctuationKind::PlusWrapping
        | PunctuationKind::PlusSaturating
        | PunctuationKind::PlusTrapping
        | PunctuationKind::PlusEqual
        | PunctuationKind::MinusWrapping
        | PunctuationKind::MinusSaturating
        | PunctuationKind::MinusTrapping
        | PunctuationKind::Arrow
        | PunctuationKind::MinusEqual
        | PunctuationKind::AsteriskWrapping
        | PunctuationKind::AsteriskSaturating
        | PunctuationKind::AsteriskTrapping
        | PunctuationKind::AsteriskEqual
        | PunctuationKind::SlashWrapping
        | PunctuationKind::SlashSaturating
        | PunctuationKind::SlashTrapping
        | PunctuationKind::SlashEqual
        | PunctuationKind::PercentWrapping
        | PunctuationKind::PercentSaturating
        | PunctuationKind::PercentTrapping
        | PunctuationKind::PercentEqual
        | PunctuationKind::LessLessWrapping
        | PunctuationKind::LessLessSaturating
        | PunctuationKind::LessLessTrapping
        | PunctuationKind::LessEqual
        | PunctuationKind::ColonColon
        | PunctuationKind::DotDotEqual
        | PunctuationKind::EqualEqual
        | PunctuationKind::ExclamationEqual
        | PunctuationKind::GreaterEqual
        | PunctuationKind::Backslash
        | PunctuationKind::Dollar
        | PunctuationKind::At
        | PunctuationKind::AndAnd
        | PunctuationKind::PipePipe
        | PunctuationKind::Apostrophe
        | PunctuationKind::Caret
        | PunctuationKind::Comma
        | PunctuationKind::Hash
        | PunctuationKind::LeftBrace
        | PunctuationKind::LeftBracket
        | PunctuationKind::LeftParen
        | PunctuationKind::RightBrace
        | PunctuationKind::RightBracket
        | PunctuationKind::RightParen
        | PunctuationKind::Semicolon
        | PunctuationKind::Question
        | PunctuationKind::Tilde => false,
    }
}

fn is_machine_clause_keyword(text: &str) -> bool {
    matches!(
        text,
        "requires"
            | "ensures"
            | "reaches"
            | "invokes"
            | "terminates"
            | "crashes"
            | "blocks"
            | "suspends"
            | "same_stack"
            | "registers"
            | "clobbers"
            | "outcomes"
            | "selectors"
            | "where"
    )
}

fn is_keyword_like_space_before_paren(text: &str) -> bool {
    matches!(
        text,
        "requires"
            | "ensures"
            | "reaches"
            | "invokes"
            | "in"
            | "by"
            | "move"
            | "mutable"
            | "const"
            | "blocks"
            | "suspends"
            | "crashes"
            | "return"
    )
}

fn is_keyword_like_space_before_bracket(text: &str) -> bool {
    matches!(
        text,
        "mutable"
            | "write"
            | "requires"
            | "ensures"
            | "reaches"
            | "in"
            | "by"
            | "move"
            | "const"
            | "return"
    )
}

/// Precompute 1-based matching delimiter indices for `( )`, `[ ]`, `{ }` in O(N),
/// and record candidate generic-list opening `<` indices in the same pass.
fn compute_matching_delimiter_indexes(tokens: &[CodeToken<'_>]) -> (Vec<u32>, Vec<u32>) {
    if tokens.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut delimiter_partner_indexes = vec![0u32; tokens.len()];
    let mut unmatched_opening_delimiters: Vec<(usize, PunctuationKind)> =
        Vec::with_capacity(tokens.len().min(64));
    let mut candidate_generic_less_indexes: Vec<u32> = Vec::new();
    for (token_index, token) in tokens.iter().enumerate() {
        match token.kind {
            TokenKind::Punctuation(PunctuationKind::LeftParen) => {
                unmatched_opening_delimiters.push((token_index, PunctuationKind::RightParen));
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => {
                unmatched_opening_delimiters.push((token_index, PunctuationKind::RightBracket));
            }
            TokenKind::Punctuation(PunctuationKind::LeftBrace) => {
                unmatched_opening_delimiters.push((token_index, PunctuationKind::RightBrace));
            }
            TokenKind::Punctuation(
                closing_punctuation_kind @ (PunctuationKind::RightParen
                | PunctuationKind::RightBracket
                | PunctuationKind::RightBrace),
            ) => {
                if let Some(&(opening_delimiter_index, expected_closing_punctuation_kind)) =
                    unmatched_opening_delimiters.last()
                    && expected_closing_punctuation_kind == closing_punctuation_kind
                {
                    unmatched_opening_delimiters.pop();
                    delimiter_partner_indexes[opening_delimiter_index] = (token_index + 1) as u32;
                    delimiter_partner_indexes[token_index] = (opening_delimiter_index + 1) as u32;
                }
            }
            TokenKind::Punctuation(PunctuationKind::Less)
                if can_start_generic_list(tokens, token_index) =>
            {
                candidate_generic_less_indexes.push(token_index as u32);
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
    }
    (delimiter_partner_indexes, candidate_generic_less_indexes)
}

// Precompute matching `<` / `>` pairs that represent generic parameter or argument lists
// (as opposed to comparisons or `>>` shifts). We allocate the partner table lazily only once
// a real generic pair is confirmed, so files with no generics pay zero allocation.
fn compute_matching_generic_bracket_indexes(
    tokens: &[CodeToken<'_>],
    matching_delimiter_indexes: &[u32],
    candidate_generic_less_indexes: &[u32],
) -> Vec<u32> {
    if candidate_generic_less_indexes.is_empty() {
        return Vec::new();
    }
    let mut generic_bracket_partner_indexes = Vec::new();
    for &opening_angle_index in candidate_generic_less_indexes {
        let opening_angle_index = opening_angle_index as usize;
        if let Some(closing_angle_index) = find_generic_closing_angle_bracket(
            tokens,
            matching_delimiter_indexes,
            opening_angle_index,
        ) {
            if generic_bracket_partner_indexes.is_empty() {
                generic_bracket_partner_indexes.resize(tokens.len(), 0);
            }
            generic_bracket_partner_indexes[opening_angle_index] = (closing_angle_index + 1) as u32;
            generic_bracket_partner_indexes[closing_angle_index] = (opening_angle_index + 1) as u32;
        }
    }
    generic_bracket_partner_indexes
}

fn can_start_generic_list(tokens: &[CodeToken<'_>], opening_angle_index: usize) -> bool {
    if opening_angle_index == 0 {
        return false;
    }
    let previous_token = &tokens[opening_angle_index - 1];
    // Turbofish `::<T>`.
    if previous_token.kind == TokenKind::Punctuation(PunctuationKind::ColonColon) {
        return true;
    }
    // Generic declaration or capitalized type name (`Foo<T>`, `machine bar<T>`, `data Baz<T>`).
    if previous_token.kind == TokenKind::Identifier {
        let identifier_starts_with_uppercase = previous_token
            .text
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase);
        if identifier_starts_with_uppercase {
            return true;
        }
        // Lowercase generic declaration name: `machine foo<T>`, `machine [] read<T>`,
        // `machine [..] range<T>`, `machine + add<T>`, `machine Foo::bar<T>`, `data bar<T>`.
        if is_preceded_by_declaration_keyword(tokens, opening_angle_index - 1) {
            return true;
        }
    }
    // `machine<T>` / `data<T>` / `domain<T>`.
    matches!(
        previous_token.kind,
        TokenKind::Keyword(KeywordKind::Machine | KeywordKind::Data)
    ) || (previous_token.kind == TokenKind::Identifier && previous_token.text == "domain")
}

fn is_preceded_by_declaration_keyword(tokens: &[CodeToken<'_>], name_token_index: usize) -> bool {
    let earliest_scan_index = name_token_index.saturating_sub(12);
    let mut scan_index = name_token_index;
    while scan_index > earliest_scan_index {
        scan_index -= 1;
        let candidate = &tokens[scan_index];
        match candidate.kind {
            TokenKind::Keyword(KeywordKind::Machine | KeywordKind::Data | KeywordKind::State) => {
                return true;
            }
            TokenKind::Identifier
                if matches!(
                    candidate.text,
                    "trait" | "domain" | "proposition" | "measure"
                ) =>
            {
                return true;
            }
            TokenKind::Punctuation(
                PunctuationKind::Semicolon
                | PunctuationKind::LeftBrace
                | PunctuationKind::RightBrace
                | PunctuationKind::LeftParen
                | PunctuationKind::RightParen
                | PunctuationKind::Comma
                | PunctuationKind::Arrow
                | PunctuationKind::Equal
                | PunctuationKind::Colon,
            ) => return false,
            TokenKind::Keyword(
                KeywordKind::Let
                | KeywordKind::Return
                | KeywordKind::Transition
                | KeywordKind::Match
                | KeywordKind::If
                | KeywordKind::Else
                | KeywordKind::While
                | KeywordKind::Loop
                | KeywordKind::When
                | KeywordKind::As
                | KeywordKind::Use,
            ) => return false,
            TokenKind::Identifier
                if matches!(
                    candidate.text,
                    "requires"
                        | "ensures"
                        | "reaches"
                        | "invokes"
                        | "terminates"
                        | "crashes"
                        | "blocks"
                        | "suspends"
                        | "where"
                        | "in"
                        | "satisfies"
                        | "access"
                ) =>
            {
                return false;
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
    }
    false
}

fn find_generic_closing_angle_bracket(
    tokens: &[CodeToken<'_>],
    matching_delimiter_indexes: &[u32],
    opening_angle_index: usize,
) -> Option<usize> {
    let mut angle_bracket_depth = 0usize;
    let mut parenthesis_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut token_index = opening_angle_index;
    while token_index < tokens.len() {
        let token_kind = tokens[token_index].kind;
        if parenthesis_depth == 0
            && bracket_depth == 0
            && matches!(
                token_kind,
                TokenKind::Punctuation(PunctuationKind::LeftParen | PunctuationKind::LeftBracket)
            )
            && matching_delimiter_indexes[token_index] != 0
        {
            token_index = matching_delimiter_indexes[token_index] as usize;
            continue;
        }
        match token_kind {
            TokenKind::Punctuation(PunctuationKind::LeftParen) => parenthesis_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightParen) => {
                if parenthesis_depth == 0 {
                    return None;
                }
                parenthesis_depth -= 1;
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                if bracket_depth == 0 {
                    return None;
                }
                bracket_depth -= 1;
            }
            TokenKind::Punctuation(
                PunctuationKind::LeftBrace
                | PunctuationKind::RightBrace
                | PunctuationKind::Semicolon,
            ) if parenthesis_depth == 0 && bracket_depth == 0 => {
                return None;
            }
            TokenKind::Punctuation(
                PunctuationKind::AndAnd
                | PunctuationKind::PipePipe
                | PunctuationKind::EqualEqual
                | PunctuationKind::ExclamationEqual
                | PunctuationKind::LessEqual
                | PunctuationKind::GreaterEqual,
            ) if parenthesis_depth == 0 && bracket_depth == 0 => {
                return None;
            }
            TokenKind::Punctuation(PunctuationKind::Less)
                if parenthesis_depth == 0 && bracket_depth == 0 =>
            {
                angle_bracket_depth += 1;
            }
            TokenKind::Punctuation(PunctuationKind::Greater)
                if parenthesis_depth == 0 && bracket_depth == 0 =>
            {
                angle_bracket_depth -= 1;
                if angle_bracket_depth == 0 {
                    // Confirm a plausible token follows the closing `>`.
                    return if has_valid_token_after_generic_close(tokens, token_index) {
                        Some(token_index)
                    } else {
                        None
                    };
                }
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
        token_index += 1;
    }
    None
}

fn has_valid_token_after_generic_close(
    tokens: &[CodeToken<'_>],
    closing_angle_index: usize,
) -> bool {
    let Some(following_token) = tokens.get(closing_angle_index + 1) else {
        return true;
    };
    match following_token.kind {
        TokenKind::Punctuation(
            PunctuationKind::LeftParen
            | PunctuationKind::LeftBrace
            | PunctuationKind::LeftBracket
            | PunctuationKind::RightParen
            | PunctuationKind::RightBracket
            | PunctuationKind::RightBrace
            | PunctuationKind::Greater
            | PunctuationKind::Comma
            | PunctuationKind::Semicolon
            | PunctuationKind::Colon
            | PunctuationKind::ColonColon
            | PunctuationKind::Equal
            | PunctuationKind::Arrow
            | PunctuationKind::Plus
            | PunctuationKind::Ampersand,
        ) => true,
        TokenKind::Keyword(KeywordKind::As) => true,
        TokenKind::Identifier => {
            matches!(
                following_token.text,
                "in" | "satisfies"
                    | "requires"
                    | "ensures"
                    | "reaches"
                    | "invokes"
                    | "terminates"
                    | "crashes"
                    | "blocks"
                    | "suspends"
                    | "access"
                    | "where"
            ) || following_token
                .text
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase)
        }
        TokenKind::NumericLiteral(_)
        | TokenKind::StringLiteral
        | TokenKind::Keyword(_)
        | TokenKind::Punctuation(_)
        | TokenKind::Whitespace
        | TokenKind::Comment(_) => false,
    }
}
