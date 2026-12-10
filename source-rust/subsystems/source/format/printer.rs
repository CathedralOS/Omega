//! Structured lossless formatter for Omega source files.
//!
//! Operates on a `TokenModel` produced from a parser-validated `TokenStream`
//! so every code token and comment is emitted verbatim from the original
//! source slice while enforcing `FormatRules`.

use super::rules::{BraceStyle, FormatRules, ParamLayout, RedundantImportAlias, TrailingComma};
use super::stream::{CodeToken, Comment, TokenModel};
use source_syntax::tokens::{CommentKind, KeywordKind, PunctuationKind, TokenKind};

pub(crate) fn print(model: &TokenModel<'_>, rules: &FormatRules) -> String {
    let mut printer = Printer {
        tokens: &model.tokens,
        rules: *rules,
        out: String::new(),
        line_start: 0,
        generic_close: compute_generic_brackets(&model.tokens),
        pipe_alias: compute_pipe_aliases(&model.tokens),
    };
    printer.format_block_items(0, model.tokens.len(), 0, BlockKind::File);
    printer.emit_eof_comments(&model.eof_comments);
    if !printer.out.is_empty() && !printer.out.ends_with('\n') {
        printer.out.push('\n');
    }
    printer.out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockKind {
    File,
    MachineBody,
    DeclBody,
    AsmBody,
}

struct Printer<'a> {
    tokens: &'a [CodeToken<'a>],
    rules: FormatRules,
    out: String,
    line_start: usize,
    /// For each token index `i`: if `tokens[i]` is `<` that opens a generic
    /// parameter/argument list, `generic_close[i] == Some(close_idx)`; if
    /// `tokens[i]` is that closing `>`, `generic_close[i] == Some(open_idx)`.
    generic_close: Vec<Option<usize>>,
    /// True for tokens that belong to a module qualifier `|alias|` preceding `::`.
    pipe_alias: Vec<bool>,
}

impl<'a> Printer<'a> {
    fn col(&self) -> usize {
        self.out.len() - self.line_start
    }

    fn push_newline(&mut self) {
        while self.out.ends_with(' ') {
            self.out.pop();
        }
        self.out.push('\n');
        self.line_start = self.out.len();
    }

    fn push_indent(&mut self, indent: usize) {
        for _ in 0..indent {
            self.out.push(' ');
        }
    }

    fn start_line(&mut self, indent: usize) {
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.push_newline();
        }
        self.push_indent(indent);
    }

    fn ensure_blank_line(&mut self) {
        if self.out.is_empty() || self.rules.max_blank_lines == 0 {
            return;
        }
        if !self.out.ends_with('\n') {
            self.push_newline();
        }
        if !self.out.ends_with("\n\n") {
            self.out.push('\n');
            self.line_start = self.out.len();
        }
    }

    fn emit_leading_comments_and_blank(
        &mut self,
        idx: usize,
        indent: usize,
        allow_leading_blank: bool,
    ) {
        let tok = &self.tokens[idx];
        if !tok.leading_comments.is_empty() {
            for (ci, c) in tok.leading_comments.iter().enumerate() {
                if (ci > 0 || allow_leading_blank) && c.blank_line_before {
                    self.ensure_blank_line();
                }
                self.start_line(indent);
                self.out.push_str(c.text);
                self.push_newline();
            }
            if tok.blank_line_before {
                self.ensure_blank_line();
            }
        } else if allow_leading_blank && tok.blank_line_before {
            self.ensure_blank_line();
        }
    }

    fn emit_inline_comments_before(&mut self, idx: usize) {
        let comments = &self.tokens[idx].inline_comments_before;
        for c in comments {
            if !self.out.is_empty() && !self.out.ends_with([' ', '\n', '(', '[']) {
                self.out.push(' ');
            }
            self.out.push_str(c.text);
            self.out.push(' ');
        }
    }

    fn emit_trailing_comment(&mut self, idx: usize) {
        if let Some(c) = self.tokens[idx].trailing_comment {
            self.out.push(' ');
            self.out.push_str(c.text);
        }
    }

    fn emit_eof_comments(&mut self, comments: &[Comment<'a>]) {
        for c in comments {
            if c.blank_line_before {
                self.ensure_blank_line();
            } else if !self.out.is_empty() && !self.out.ends_with('\n') {
                self.push_newline();
            }
            self.out.push_str(c.text);
            self.push_newline();
        }
    }

    /// Emit a single code token's raw text plus any inline comments before it.
    fn emit_token_text(&mut self, idx: usize) {
        self.emit_inline_comments_before(idx);
        self.out.push_str(self.tokens[idx].text);
    }

    /// Emit any trailing comment on `prev_idx`, any leading comments on `cur_idx`,
    /// or the appropriate inline spacing between them. Never drops a comment.
    fn emit_gap(&mut self, prev_idx: Option<usize>, cur_idx: usize, indent: usize, is_first: bool) {
        let mut broke = false;
        if let Some(prev) = prev_idx
            && self.tokens[prev].trailing_comment.is_some()
        {
            self.emit_trailing_comment(prev);
            broke = true;
        }
        if !is_first && !self.tokens[cur_idx].leading_comments.is_empty() {
            self.emit_leading_comments_and_blank(cur_idx, indent, false);
            broke = true;
        }
        if broke {
            self.start_line(indent);
        } else if let Some(prev) = prev_idx
            && self.needs_space(prev, cur_idx)
        {
            self.out.push(' ');
        }
    }

    /// Emit a token inside a single-line span, flushing any trailing or leading
    /// comments safely onto their own line so no comment is ever lost.
    fn emit_token_in_expr(
        &mut self,
        idx: usize,
        prev_idx: Option<usize>,
        indent: usize,
        is_first: bool,
    ) {
        self.emit_gap(prev_idx, idx, indent, is_first);
        self.emit_token_text(idx);
    }

    // --- Block formatting ---------------------------------------------------

    fn format_block_items(&mut self, start: usize, end: usize, indent: usize, kind: BlockKind) {
        match kind {
            BlockKind::AsmBody => {
                self.format_asm_body(start, end, indent);
                return;
            }
            BlockKind::File | BlockKind::MachineBody | BlockKind::DeclBody => {}
        }

        let mut pos = start;
        let mut first_item = true;
        while pos < end {
            self.emit_leading_comments_and_blank(pos, indent, !first_item);
            first_item = false;

            if self.is_use_item(pos, end) {
                pos = self.format_use_item(pos, end, indent);
            } else if let Some(machine_kw) = self.detect_machine_decl(pos, end) {
                pos = self.format_machine_decl(pos, machine_kw, end, indent);
            } else if self.is_transition_or_match(pos, end) {
                pos = self.format_transition_stmt(pos, end, indent);
            } else if self.is_asm_stmt(pos, end) {
                pos = self.format_asm_stmt(pos, end, indent);
            } else if self.is_decl_with_block(pos, end) {
                pos = self.format_decl_block_item(pos, end, indent);
            } else {
                pos = self.format_statement(pos, end, indent);
            }
        }
    }

    // --- `use ...;` ---------------------------------------------------------

    fn is_use_item(&self, pos: usize, end: usize) -> bool {
        pos < end && self.tokens[pos].kind == TokenKind::Keyword(KeywordKind::Use)
    }

    fn redundant_import_alias_start(&self, start: usize, item_end: usize) -> Option<usize> {
        if !matches!(
            self.rules.redundant_import_alias,
            RedundantImportAlias::Strip
        ) || item_end < start + 7
        {
            return None;
        }
        let semi = item_end - 1;
        if self.tokens[semi].kind != TokenKind::Punctuation(PunctuationKind::Semicolon) {
            return None;
        }
        let alias_idx = semi - 1;
        let as_idx = semi - 2;
        let omg_idx = semi - 3;
        let dot_idx = semi - 4;
        let stem_idx = semi - 5;
        if self.tokens[alias_idx].kind != TokenKind::Identifier
            || self.tokens[as_idx].kind != TokenKind::Keyword(KeywordKind::As)
            || self.tokens[omg_idx].kind != TokenKind::Identifier
            || self.tokens[omg_idx].text != "omg"
            || self.tokens[dot_idx].kind != TokenKind::Punctuation(PunctuationKind::Dot)
            || self.tokens[stem_idx].kind != TokenKind::Identifier
        {
            return None;
        }
        // Only strip when `<stem>` is the entire final filename component (a
        // single identifier immediately after `use` or `/`), matching the
        // parser's implicit default alias rule in `parse_use_item`.
        if !matches!(
            self.tokens[stem_idx - 1].kind,
            TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
        ) {
            return None;
        }
        (self.tokens[stem_idx].text == self.tokens[alias_idx].text).then_some(as_idx)
    }

    fn format_use_item(&mut self, start: usize, end: usize, indent: usize) -> usize {
        self.start_line(indent);
        let semi = self.find_top_level(start, end, PunctuationKind::Semicolon);
        let item_end = semi.map_or(end, |s| s + 1);
        let skip_as = self.redundant_import_alias_start(start, item_end);
        let mut prev_emitted: Option<usize> = None;
        let mut broke = false;
        for i in start..item_end {
            let tok = &self.tokens[i];
            let skipped = skip_as.is_some_and(|as_idx| i == as_idx || i == as_idx + 1);
            if i > start && self.tokens[i - 1].trailing_comment.is_some() {
                self.emit_trailing_comment(i - 1);
                broke = true;
            }
            if i > start && !tok.leading_comments.is_empty() {
                self.emit_leading_comments_and_blank(i, indent + self.rules.indent_width, false);
                broke = true;
            }
            if skipped {
                if !tok.inline_comments_before.is_empty() {
                    if broke {
                        self.start_line(indent + self.rules.indent_width);
                        broke = false;
                    }
                    self.emit_inline_comments_before(i);
                }
                continue;
            }
            if i == start {
                self.emit_token_text(i);
            } else {
                if broke {
                    self.start_line(indent + self.rules.indent_width);
                    broke = false;
                } else if let Some(prev) = prev_emitted
                    && (tok.kind == TokenKind::Keyword(KeywordKind::As)
                        || self.tokens[prev].kind == TokenKind::Keyword(KeywordKind::Use)
                        || self.tokens[prev].kind == TokenKind::Keyword(KeywordKind::As))
                {
                    self.out.push(' ');
                }
                self.emit_token_text(i);
            }
            prev_emitted = Some(i);
            if i + 1 == item_end {
                self.emit_trailing_comment(i);
            }
        }
        self.push_newline();
        item_end
    }

    // --- `machine` declarations ---------------------------------------------

    fn detect_machine_decl(&self, pos: usize, end: usize) -> Option<usize> {
        let mut i = pos;
        if i < end && self.tokens[i].kind == TokenKind::Keyword(KeywordKind::Public) {
            i += 1;
        }
        if i < end && self.is_ident(i, "boundary") {
            i += 1;
        }
        if i < end && self.is_ident(i, "asm") {
            i += 1;
        }
        if i < end && self.tokens[i].kind == TokenKind::Keyword(KeywordKind::Machine) {
            // `machine(...)` without a name is a machine type expression, not a declaration.
            if i + 1 < end
                && self.tokens[i + 1].kind != TokenKind::Punctuation(PunctuationKind::LeftParen)
            {
                return Some(i);
            }
        }
        None
    }

    fn format_machine_decl(
        &mut self,
        start: usize,
        machine_kw: usize,
        end: usize,
        indent: usize,
    ) -> usize {
        self.start_line(indent);

        // Emit modifiers (`public`, `boundary`, `asm`) + `machine`.
        let mut prev: Option<usize> = None;
        for i in start..=machine_kw {
            self.emit_token_in_expr(i, prev, indent, i == start);
            prev = Some(i);
        }

        // Find parameter list `(` or header end (`{` / `;`).
        let mut cur = machine_kw + 1;
        // Scan name, optional operator, path, and optional `<generics>` until `(` or clause or `{`/`;`.
        let name_end = self.scan_machine_name_and_generics(cur, end);
        for i in cur..name_end {
            self.emit_token_in_expr(i, prev, indent, false);
            prev = Some(i);
        }
        cur = name_end;

        // Locate matching `(` ... `)` for parameters if present.
        let params_range = if cur < end
            && self.tokens[cur].kind == TokenKind::Punctuation(PunctuationKind::LeftParen)
        {
            self.find_matching_delim(cur, end).map(|close| (cur, close))
        } else {
            None
        };

        // Peek past params to check if a `-> ReturnType` immediately follows `)`.
        let after_params = params_range.map_or(cur, |(_, close)| close + 1);
        let has_immediate_return = after_params < end
            && self.tokens[after_params].kind == TokenKind::Punctuation(PunctuationKind::Arrow);

        let mut last_header_tok = prev;
        if let Some((lparen, rparen)) = params_range {
            if let Some(p) = prev
                && (self.tokens[p].trailing_comment.is_some()
                    || !self.tokens[lparen].leading_comments.is_empty())
            {
                self.emit_gap(Some(p), lparen, indent, false);
            }
            self.format_machine_params(lparen, rparen, indent, has_immediate_return);
            last_header_tok = Some(rparen);
            cur = rparen + 1;
        }

        // Locate the body `{` or terminating `;`.
        let body_or_semi = self.find_decl_body_or_semi(cur, end);
        let header_end = body_or_semi.unwrap_or(end);

        // Split `cur..header_end` into optional immediate `-> RetType` + clauses.
        let mut clauses_start = cur;
        if cur < header_end
            && self.tokens[cur].kind == TokenKind::Punctuation(PunctuationKind::Arrow)
        {
            let ret_end = self.scan_until_clause_start(cur + 1, header_end);
            self.emit_gap(last_header_tok, cur, indent, false);
            self.emit_token_text(cur);
            if cur + 1 < ret_end {
                self.emit_gap(Some(cur), cur + 1, indent + self.rules.indent_width, false);
                self.format_inline_tokens(cur + 1, ret_end, indent + self.rules.indent_width);
                last_header_tok = Some(ret_end - 1);
            } else {
                last_header_tok = Some(cur);
            }
            clauses_start = ret_end;
        }

        // Split remaining header tokens into individual clauses.
        let clauses = self.split_header_clauses(clauses_start, header_end);
        let has_clauses = !clauses.is_empty();
        if has_clauses {
            if let Some(t) = last_header_tok {
                self.emit_trailing_comment(t);
            }
            last_header_tok = None;
            for &(c_start, c_end) in &clauses {
                self.emit_leading_comments_and_blank(
                    c_start,
                    indent + self.rules.clause_indent,
                    false,
                );
                self.start_line(indent + self.rules.clause_indent);
                self.format_clause(c_start, c_end, indent + self.rules.clause_indent);
                if c_end > c_start {
                    self.emit_trailing_comment(c_end - 1);
                }
            }
        }

        let is_asm_machine = (start..machine_kw).any(|i| self.is_ident(i, "asm"));

        match body_or_semi {
            Some(tok_idx)
                if self.tokens[tok_idx].kind
                    == TokenKind::Punctuation(PunctuationKind::Semicolon) =>
            {
                let mut broke = false;
                if let Some(t) = last_header_tok
                    && self.tokens[t].trailing_comment.is_some()
                {
                    self.emit_trailing_comment(t);
                    broke = true;
                }
                if !self.tokens[tok_idx].leading_comments.is_empty() {
                    self.emit_leading_comments_and_blank(tok_idx, indent, false);
                    broke = true;
                }
                if broke {
                    self.start_line(indent);
                }
                self.emit_token_text(tok_idx);
                self.emit_trailing_comment(tok_idx);
                self.push_newline();
                tok_idx + 1
            }
            Some(lbrace)
                if self.tokens[lbrace].kind
                    == TokenKind::Punctuation(PunctuationKind::LeftBrace) =>
            {
                let rbrace = self.find_matching_delim(lbrace, end).unwrap_or(end - 1);
                let mut broke = false;
                if let Some(t) = last_header_tok
                    && self.tokens[t].trailing_comment.is_some()
                {
                    self.emit_trailing_comment(t);
                    broke = true;
                }
                if !self.tokens[lbrace].leading_comments.is_empty() {
                    self.emit_leading_comments_and_blank(lbrace, indent, false);
                    broke = true;
                }
                if broke {
                    self.start_line(indent);
                    self.emit_token_text(lbrace);
                } else {
                    match self.rules.machine_braces {
                        BraceStyle::HybridByClauses if has_clauses => {
                            self.start_line(indent);
                            self.emit_token_text(lbrace);
                        }
                        BraceStyle::HybridByClauses | BraceStyle::SameLine => {
                            self.out.push(' ');
                            self.emit_token_text(lbrace);
                        }
                    }
                }
                self.emit_trailing_comment(lbrace);
                self.push_newline();

                let body_kind = if is_asm_machine {
                    BlockKind::AsmBody
                } else {
                    BlockKind::MachineBody
                };
                if lbrace + 1 < rbrace {
                    self.format_block_items(
                        lbrace + 1,
                        rbrace,
                        indent + self.rules.indent_width,
                        body_kind,
                    );
                }
                self.emit_leading_comments_and_blank(
                    rbrace,
                    indent + self.rules.indent_width,
                    false,
                );
                self.start_line(indent);
                self.emit_token_text(rbrace);
                self.emit_trailing_comment(rbrace);
                self.push_newline();
                rbrace + 1
            }
            _ => {
                if let Some(t) = last_header_tok {
                    self.emit_trailing_comment(t);
                }
                self.push_newline();
                header_end
            }
        }
    }

    fn emit_list_item_comma_and_trailing(
        &mut self,
        item_start: usize,
        item_end: usize,
        comma: Option<usize>,
        is_last: bool,
        indent: usize,
    ) {
        if let Some(c_idx) = comma {
            let keep_comma = !is_last || !matches!(self.rules.trailing_comma, TrailingComma::Never);
            let item_has_trailing =
                item_end > item_start && self.tokens[item_end - 1].trailing_comment.is_some();
            let comma_has_leading = !self.tokens[c_idx].leading_comments.is_empty();
            if item_has_trailing {
                self.emit_trailing_comment(item_end - 1);
            }
            if comma_has_leading {
                self.emit_leading_comments_and_blank(c_idx, indent, false);
            }
            if keep_comma {
                if item_has_trailing || comma_has_leading {
                    self.start_line(indent);
                }
                self.emit_token_text(c_idx);
                self.emit_trailing_comment(c_idx);
            } else {
                let has_inline = !self.tokens[c_idx].inline_comments_before.is_empty();
                let has_trailing = self.tokens[c_idx].trailing_comment.is_some();
                if (item_has_trailing || comma_has_leading) && (has_inline || has_trailing) {
                    self.start_line(indent);
                }
                self.emit_inline_comments_before(c_idx);
                self.emit_trailing_comment(c_idx);
            }
        } else if item_end > item_start {
            self.emit_trailing_comment(item_end - 1);
        }
    }

    fn format_machine_params(
        &mut self,
        lparen: usize,
        rparen: usize,
        indent: usize,
        has_return: bool,
    ) {
        let items = self.split_comma_list(lparen + 1, rparen);
        let has_internal_comments = self.tokens[lparen].trailing_comment.is_some()
            || !self.tokens[rparen].leading_comments.is_empty()
            || !self.tokens[rparen].inline_comments_before.is_empty();

        if items.is_empty() && !has_internal_comments {
            if has_return && self.rules.break_empty_params_before_return {
                self.emit_token_text(lparen);
                self.push_newline();
                self.start_line(indent);
                self.emit_token_text(rparen);
            } else {
                self.emit_token_text(lparen);
                self.emit_token_text(rparen);
            }
            return;
        }

        match self.rules.param_layout {
            ParamLayout::Vertical => {
                self.emit_token_text(lparen);
                self.emit_trailing_comment(lparen);
                self.push_newline();
                let item_indent = indent + self.rules.indent_width;
                for (idx, &(p_start, p_end, comma)) in items.iter().enumerate() {
                    let is_last = idx + 1 == items.len();
                    self.emit_leading_comments_and_blank(p_start, item_indent, idx > 0);
                    self.start_line(item_indent);
                    self.format_inline_tokens(p_start, p_end, item_indent);
                    self.emit_list_item_comma_and_trailing(
                        p_start,
                        p_end,
                        comma,
                        is_last,
                        item_indent,
                    );
                    self.push_newline();
                }
                self.emit_leading_comments_and_blank(rparen, item_indent, false);
                self.start_line(indent);
                self.emit_token_text(rparen);
            }
        }
    }

    fn format_clause(&mut self, start: usize, end: usize, indent: usize) {
        let flat_width = self.measure_inline_width(start, end);
        let has_internal_comments = self.range_has_internal_comments(start, end);
        if !has_internal_comments && indent + flat_width <= self.rules.max_width {
            self.format_inline_tokens(start, end, indent);
            return;
        }
        // Wrap long `requires` / `ensures` clauses cleanly before top-level `&&` / `||`.
        let cont_indent = indent + self.rules.indent_width;
        let mut prev: Option<usize> = None;
        let mut i = start;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        while i < end {
            let kind = self.tokens[i].kind;
            let at_top = paren == 0 && bracket == 0 && brace == 0;
            if at_top
                && i > start
                && matches!(
                    kind,
                    TokenKind::Punctuation(PunctuationKind::AndAnd | PunctuationKind::PipePipe)
                )
            {
                if let Some(p) = prev {
                    self.emit_trailing_comment(p);
                }
                self.emit_leading_comments_and_blank(i, cont_indent, false);
                self.start_line(cont_indent);
                self.emit_token_text(i);
                prev = Some(i);
                i += 1;
                continue;
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                _ => {}
            }
            self.emit_token_in_expr(i, prev, cont_indent, i == start);
            prev = Some(i);
            i += 1;
        }
    }

    // --- `transition` / `match` ---------------------------------------------

    fn is_transition_or_match(&self, pos: usize, end: usize) -> bool {
        pos < end
            && matches!(
                self.tokens[pos].kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            )
    }

    fn format_transition_stmt(&mut self, start: usize, end: usize, indent: usize) -> usize {
        self.start_line(indent);
        let next = self.format_transition_expr(start, end, indent);
        if next < end
            && self.tokens[next].kind == TokenKind::Punctuation(PunctuationKind::Semicolon)
        {
            let mut broke = false;
            if next > start && self.tokens[next - 1].trailing_comment.is_some() {
                self.emit_trailing_comment(next - 1);
                broke = true;
            }
            if !self.tokens[next].leading_comments.is_empty() {
                self.emit_leading_comments_and_blank(next, indent, false);
                broke = true;
            }
            if broke {
                self.start_line(indent);
            }
            self.emit_token_text(next);
            self.emit_trailing_comment(next);
            self.push_newline();
            next + 1
        } else {
            if next > start {
                self.emit_trailing_comment(next - 1);
            }
            self.push_newline();
            next
        }
    }

    fn format_transition_expr(&mut self, start: usize, end: usize, indent: usize) -> usize {
        let Some(lbrace) = self.find_top_level(start + 1, end, PunctuationKind::LeftBrace) else {
            self.format_inline_tokens(start, end, indent);
            return end;
        };
        let rbrace = self.find_matching_delim(lbrace, end).unwrap_or(end - 1);

        // Emit `transition` / `match` + optional scrutinee.
        self.emit_token_text(start);
        if start + 1 < lbrace {
            self.emit_gap(
                Some(start),
                start + 1,
                indent + self.rules.indent_width,
                false,
            );
            self.format_expr_range(start + 1, lbrace, indent + self.rules.indent_width);
        }

        // Control brace style (`SameLine`: `transition clicked {`).
        let mut broke_before_lbrace = false;
        let before_lbrace = lbrace - 1;
        if self.tokens[before_lbrace].trailing_comment.is_some() {
            self.emit_trailing_comment(before_lbrace);
            broke_before_lbrace = true;
        }
        if !self.tokens[lbrace].leading_comments.is_empty() {
            self.emit_leading_comments_and_blank(lbrace, indent, false);
            broke_before_lbrace = true;
        }
        if broke_before_lbrace {
            self.start_line(indent);
            self.emit_token_text(lbrace);
        } else {
            match self.rules.control_braces {
                BraceStyle::SameLine | BraceStyle::HybridByClauses => {
                    self.out.push(' ');
                    self.emit_token_text(lbrace);
                }
            }
        }
        self.emit_trailing_comment(lbrace);
        self.push_newline();

        if lbrace + 1 < rbrace {
            self.format_transition_arms(lbrace + 1, rbrace, indent + self.rules.indent_width);
        }
        self.emit_leading_comments_and_blank(rbrace, indent + self.rules.indent_width, false);
        self.start_line(indent);
        self.emit_token_text(rbrace);
        // Caller owns `rbrace.trailing_comment`.
        rbrace + 1
    }

    fn format_transition_arms(&mut self, start: usize, end: usize, indent: usize) {
        let arms = self.split_transition_arms(start, end);
        for (idx, &(a_start, a_end, comma)) in arms.iter().enumerate() {
            let is_last = idx + 1 == arms.len();
            self.emit_leading_comments_and_blank(a_start, indent, idx > 0);
            self.start_line(indent);

            if let Some(arrow) = self.find_top_level(a_start, a_end, PunctuationKind::Arrow) {
                self.format_inline_tokens(a_start, arrow, indent);
                let prev_before_arrow = if arrow > a_start {
                    Some(arrow - 1)
                } else {
                    None
                };
                self.emit_gap(prev_before_arrow, arrow, indent, arrow == a_start);
                self.emit_token_text(arrow);
                let rhs_start = arrow + 1;
                if rhs_start < a_end {
                    let flat_rhs = self.measure_inline_width(rhs_start, a_end);
                    let rhs_is_block = self.tokens[rhs_start].kind
                        == TokenKind::Punctuation(PunctuationKind::LeftBrace);
                    let rhs_is_multiline = self.expr_wants_multiline(rhs_start, a_end);
                    let arrow_has_trailing = self.tokens[arrow].trailing_comment.is_some();
                    let rhs_has_leading = !self.tokens[rhs_start].leading_comments.is_empty();
                    if rhs_is_block && !arrow_has_trailing && !rhs_has_leading {
                        self.out.push(' ');
                        self.format_inline_brace_block(rhs_start, a_end, indent);
                    } else if !rhs_is_block
                        && !rhs_is_multiline
                        && !arrow_has_trailing
                        && !rhs_has_leading
                        && self.col() + 1 + flat_rhs <= self.rules.max_width
                    {
                        self.out.push(' ');
                        self.format_expr_range(rhs_start, a_end, indent + self.rules.indent_width);
                    } else {
                        self.emit_trailing_comment(arrow);
                        self.emit_leading_comments_and_blank(
                            rhs_start,
                            indent + self.rules.indent_width,
                            false,
                        );
                        self.start_line(indent + self.rules.indent_width);
                        if rhs_is_block {
                            self.format_inline_brace_block(
                                rhs_start,
                                a_end,
                                indent + self.rules.indent_width,
                            );
                        } else {
                            self.format_expr_range(
                                rhs_start,
                                a_end,
                                indent + self.rules.indent_width,
                            );
                        }
                    }
                } else {
                    self.emit_trailing_comment(arrow);
                }
            } else {
                self.format_expr_range(a_start, a_end, indent);
            }

            self.emit_list_item_comma_and_trailing(a_start, a_end, comma, is_last, indent);
            self.push_newline();
        }
    }

    fn format_inline_brace_block(&mut self, lbrace: usize, end: usize, indent: usize) {
        let rbrace = self.find_matching_delim(lbrace, end).unwrap_or(end - 1);
        self.emit_token_text(lbrace);
        self.emit_trailing_comment(lbrace);
        self.push_newline();
        if lbrace + 1 < rbrace {
            self.format_block_items(
                lbrace + 1,
                rbrace,
                indent + self.rules.indent_width,
                BlockKind::MachineBody,
            );
        }
        self.emit_leading_comments_and_blank(rbrace, indent + self.rules.indent_width, false);
        self.start_line(indent);
        self.emit_token_text(rbrace);
    }

    // --- `asm` blocks -------------------------------------------------------

    fn is_asm_stmt(&self, pos: usize, end: usize) -> bool {
        pos < end
            && self.is_ident(pos, "asm")
            && self
                .find_top_level(pos + 1, end, PunctuationKind::LeftBrace)
                .is_some()
    }

    fn format_asm_stmt(&mut self, start: usize, end: usize, indent: usize) -> usize {
        self.start_line(indent);
        let Some(lbrace) = self.find_top_level(start + 1, end, PunctuationKind::LeftBrace) else {
            return self.format_statement(start, end, indent);
        };
        let rbrace = self.find_matching_delim(lbrace, end).unwrap_or(end - 1);
        self.format_inline_tokens(start, lbrace, indent);
        self.emit_gap(Some(lbrace - 1), lbrace, indent, false);

        let body_flat = self.measure_inline_width(lbrace + 1, rbrace);
        let has_comments = self.range_has_internal_comments(lbrace, rbrace + 1);
        let originally_multiline = self.tokens[lbrace].span.end < self.tokens[rbrace].span.start
            && self.tokens[lbrace + 1..=rbrace]
                .iter()
                .any(|t| t.blank_line_before);

        if !has_comments
            && !originally_multiline
            && self.col() + 4 + body_flat <= self.rules.max_width
        {
            self.emit_token_text(lbrace);
            if lbrace + 1 < rbrace {
                self.out.push(' ');
                self.format_inline_tokens(lbrace + 1, rbrace, indent);
                self.out.push(' ');
            }
            self.emit_token_text(rbrace);
        } else {
            self.emit_token_text(lbrace);
            self.emit_trailing_comment(lbrace);
            self.push_newline();
            self.format_asm_body(lbrace + 1, rbrace, indent + self.rules.indent_width);
            self.emit_leading_comments_and_blank(rbrace, indent + self.rules.indent_width, false);
            self.start_line(indent);
            self.emit_token_text(rbrace);
        }

        let mut next = rbrace + 1;
        if next < end
            && self.tokens[next].kind == TokenKind::Punctuation(PunctuationKind::Semicolon)
        {
            let mut broke = false;
            if self.tokens[rbrace].trailing_comment.is_some() {
                self.emit_trailing_comment(rbrace);
                broke = true;
            }
            if !self.tokens[next].leading_comments.is_empty() {
                self.emit_leading_comments_and_blank(next, indent, false);
                broke = true;
            }
            if broke {
                self.start_line(indent);
            }
            self.emit_token_text(next);
            self.emit_trailing_comment(next);
            next += 1;
        } else {
            self.emit_trailing_comment(rbrace);
        }
        self.push_newline();
        next
    }

    fn format_asm_body(&mut self, start: usize, end: usize, indent: usize) {
        let mut pos = start;
        let mut first = true;
        while pos < end {
            self.emit_leading_comments_and_blank(pos, indent, !first);
            first = false;
            self.start_line(indent);
            let semi = self.find_top_level(pos, end, PunctuationKind::Semicolon);
            let seg_end = semi.map_or(end, |s| s + 1);
            self.format_inline_tokens(pos, seg_end, indent);
            if seg_end > pos {
                self.emit_trailing_comment(seg_end - 1);
            }
            self.push_newline();
            pos = seg_end;
        }
    }

    // --- `data` / `trait` / `satisfies` / `domain` / `state` / `namespace` --

    fn is_decl_with_block(&self, pos: usize, end: usize) -> bool {
        let mut i = pos;
        if i < end && self.tokens[i].kind == TokenKind::Keyword(KeywordKind::Public) {
            i += 1;
        }
        if i < end && self.is_ident(i, "boundary") {
            i += 1;
        }
        if i >= end {
            return false;
        }
        let is_decl_kw = matches!(
            self.tokens[i].kind,
            TokenKind::Keyword(KeywordKind::Data | KeywordKind::State | KeywordKind::Struct)
        ) || self.is_ident(i, "trait")
            || self.is_ident(i, "namespace")
            || self.is_ident(i, "proposition")
            || self.is_ident(i, "proof")
            || self.is_ident(i, "lemma");

        let next_delim = self.find_decl_body_or_semi(pos, end);
        let opens_brace = next_delim.is_some_and(|d| {
            self.tokens[d].kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
        });
        if is_decl_kw && opens_brace {
            // Exclude `data Foo = Bar { ... };` (alias to record literal) by checking no top-level `=` before `{`.
            let lbrace = next_delim.unwrap();
            return self
                .find_top_level(pos, lbrace, PunctuationKind::Equal)
                .is_none();
        }
        // Also recognize `public Impl satisfies Trait { ... }` conformances!
        if opens_brace {
            let lbrace = next_delim.unwrap();
            let has_satisfies = (pos..lbrace)
                .any(|k| self.is_ident(k, "satisfies") && self.is_at_top_level(pos, k));
            let has_equal = self
                .find_top_level(pos, lbrace, PunctuationKind::Equal)
                .is_some();
            if has_satisfies && !has_equal {
                return true;
            }
        }
        false
    }

    fn format_decl_block_item(&mut self, start: usize, end: usize, indent: usize) -> usize {
        self.start_line(indent);
        let Some(lbrace) = self.find_decl_body_or_semi(start, end) else {
            return self.format_statement(start, end, indent);
        };
        let rbrace = self.find_matching_delim(lbrace, end).unwrap_or(end - 1);

        // Split header before `{` into head + optional clauses (`requires`, `ensures`, `access`).
        let clause_start = self.find_decl_clause_start(start, lbrace);
        self.format_inline_tokens(start, clause_start, indent);
        let clauses = self.split_decl_clauses(clause_start, lbrace);
        let has_clauses = !clauses.is_empty();
        let mut head_had_trailing = false;
        if clause_start > start && self.tokens[clause_start - 1].trailing_comment.is_some() {
            self.emit_trailing_comment(clause_start - 1);
            head_had_trailing = true;
        }
        for &(c_start, c_end) in &clauses {
            self.emit_leading_comments_and_blank(c_start, indent + self.rules.clause_indent, false);
            self.start_line(indent + self.rules.clause_indent);
            self.format_clause(c_start, c_end, indent + self.rules.clause_indent);
            if c_end > c_start {
                self.emit_trailing_comment(c_end - 1);
            }
        }

        // Empty marker declarations like `public data BootMemory {}` stay compact `{}`.
        let is_empty = lbrace + 1 == rbrace
            && !head_had_trailing
            && self.tokens[lbrace].trailing_comment.is_none()
            && self.tokens[rbrace].leading_comments.is_empty()
            && self.tokens[lbrace].leading_comments.is_empty()
            && self.tokens[lbrace].inline_comments_before.is_empty()
            && self.tokens[rbrace].inline_comments_before.is_empty();
        if is_empty && !has_clauses {
            self.out.push(' ');
            self.emit_token_text(lbrace);
            self.emit_token_text(rbrace);
            self.emit_trailing_comment(rbrace);
            self.push_newline();
            return rbrace + 1;
        }

        let mut broke_before_lbrace = head_had_trailing && !has_clauses;
        if !self.tokens[lbrace].leading_comments.is_empty() {
            self.emit_leading_comments_and_blank(lbrace, indent, false);
            broke_before_lbrace = true;
        }
        if broke_before_lbrace {
            self.start_line(indent);
            self.emit_token_text(lbrace);
        } else {
            match self.rules.decl_braces {
                BraceStyle::HybridByClauses if has_clauses => {
                    self.start_line(indent);
                    self.emit_token_text(lbrace);
                }
                BraceStyle::HybridByClauses | BraceStyle::SameLine => {
                    self.out.push(' ');
                    self.emit_token_text(lbrace);
                }
            }
        }
        self.emit_trailing_comment(lbrace);
        self.push_newline();

        if lbrace + 1 < rbrace {
            self.format_block_items(
                lbrace + 1,
                rbrace,
                indent + self.rules.indent_width,
                BlockKind::DeclBody,
            );
        }
        self.emit_leading_comments_and_blank(rbrace, indent + self.rules.indent_width, false);
        self.start_line(indent);
        self.emit_token_text(rbrace);
        self.emit_trailing_comment(rbrace);
        self.push_newline();
        rbrace + 1
    }

    // --- Statements & expressions -------------------------------------------

    fn format_statement(&mut self, start: usize, end: usize, indent: usize) -> usize {
        self.start_line(indent);
        let (stmt_end, semi) = self.find_statement_end(start, end);
        self.format_expr_range(start, stmt_end, indent);
        if let Some(s) = semi {
            let mut broke = false;
            if stmt_end > start && self.tokens[stmt_end - 1].trailing_comment.is_some() {
                self.emit_trailing_comment(stmt_end - 1);
                broke = true;
            }
            if !self.tokens[s].leading_comments.is_empty() {
                self.emit_leading_comments_and_blank(s, indent, false);
                broke = true;
            }
            if broke {
                self.start_line(indent);
            }
            self.emit_token_text(s);
            self.emit_trailing_comment(s);
            self.push_newline();
            s + 1
        } else {
            if stmt_end > start {
                self.emit_trailing_comment(stmt_end - 1);
            }
            self.push_newline();
            stmt_end
        }
    }

    fn find_statement_end(&self, start: usize, end: usize) -> (usize, Option<usize>) {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        for i in start..end {
            let at_top = paren == 0 && bracket == 0 && brace == 0;
            if at_top {
                if self.tokens[i].kind == TokenKind::Punctuation(PunctuationKind::Semicolon) {
                    return (i, Some(i));
                }
                if i > start
                    && (self.detect_machine_decl(i, end).is_some()
                        || self.is_decl_with_block(i, end))
                {
                    return (i, None);
                }
            }
            match self.tokens[i].kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                _ => {}
            }
        }
        (end, None)
    }

    fn format_expr_range(&mut self, start: usize, end: usize, indent: usize) {
        if start >= end {
            return;
        }
        let mut i = start;
        let mut prev: Option<usize> = None;
        while i < end {
            let tok = &self.tokens[i];
            if matches!(
                tok.kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            ) && self
                .find_top_level(i + 1, end, PunctuationKind::LeftBrace)
                .is_some()
            {
                self.emit_gap(prev, i, indent, i == start);
                let next = self.format_transition_expr(i, end, indent);
                prev = Some(next - 1);
                i = next;
                continue;
            }

            // Format structured delimited lists (`[...]`, `{...}`, `(...)`) with width awareness.
            if tok.kind == TokenKind::Punctuation(PunctuationKind::LeftBracket)
                && let Some(rbracket) = self.find_matching_delim(i, end)
            {
                self.emit_gap(prev, i, indent, i == start);
                self.format_bracket_list(i, rbracket, indent);
                prev = Some(rbracket);
                i = rbracket + 1;
                continue;
            }

            if tok.kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                && let Some(rbrace) = self.find_matching_delim(i, end)
            {
                self.emit_gap(prev, i, indent, i == start);
                self.format_record_or_block_brace(i, rbrace, indent);
                prev = Some(rbrace);
                i = rbrace + 1;
                continue;
            }

            if tok.kind == TokenKind::Punctuation(PunctuationKind::LeftParen)
                && let Some(rparen) = self.find_matching_delim(i, end)
            {
                self.emit_gap(prev, i, indent, i == start);
                self.format_paren_expr(i, rparen, indent);
                prev = Some(rparen);
                i = rparen + 1;
                continue;
            }

            // Break long chains (`chain_width`) before `.` if we're already past `chain_width`
            // on the current expression or if `col()` would exceed `max_width`.
            if tok.kind == TokenKind::Punctuation(PunctuationKind::Dot)
                && self.col() > indent + self.rules.chain_width
                && i + 1 < end
                && self.tokens[i + 1].kind == TokenKind::Identifier
            {
                // Only break `.method(...)` call chains, not simple field reads `a.b`.
                let after_ident = i + 2;
                let is_method = after_ident < end
                    && matches!(
                        self.tokens[after_ident].kind,
                        TokenKind::Punctuation(
                            PunctuationKind::LeftParen | PunctuationKind::ColonColon
                        )
                    );
                if is_method {
                    if let Some(p) = prev {
                        self.emit_trailing_comment(p);
                    }
                    if i > start {
                        self.emit_leading_comments_and_blank(
                            i,
                            indent + self.rules.indent_width,
                            false,
                        );
                    }
                    self.start_line(indent + self.rules.indent_width);
                    self.emit_token_text(i);
                    prev = Some(i);
                    i += 1;
                    continue;
                }
            }

            // Break long binary expressions before `&&` / `||` when exceeding `max_width`.
            if i > start
                && matches!(
                    tok.kind,
                    TokenKind::Punctuation(PunctuationKind::AndAnd | PunctuationKind::PipePipe)
                )
                && self.col() > self.rules.max_width.saturating_sub(20)
            {
                if let Some(p) = prev {
                    self.emit_trailing_comment(p);
                }
                self.emit_leading_comments_and_blank(i, indent + self.rules.indent_width, false);
                self.start_line(indent + self.rules.indent_width);
                self.emit_token_text(i);
                prev = Some(i);
                i += 1;
                continue;
            }

            self.emit_token_in_expr(i, prev, indent + self.rules.indent_width, i == start);
            prev = Some(i);
            i += 1;
        }
    }

    fn format_bracket_list(&mut self, lbracket: usize, rbracket: usize, indent: usize) {
        let items = self.split_comma_list(lbracket + 1, rbracket);
        let is_array_literal = items.len() >= 2 || (items.len() == 1 && items[0].2.is_some());
        if !is_array_literal {
            self.format_inline_tokens(lbracket, rbracket + 1, indent);
            return;
        }
        let flat = self.measure_inline_width(lbracket, rbracket + 1);
        let has_comments = self.range_has_internal_comments(lbracket, rbracket + 1);
        let has_multiline = self.expr_wants_multiline(lbracket + 1, rbracket);
        if !has_comments
            && !has_multiline
            && flat <= self.rules.array_width
            && self.col() + flat <= self.rules.max_width
        {
            self.emit_token_text(lbracket);
            for (idx, &(s, e, comma)) in items.iter().enumerate() {
                if idx > 0 {
                    self.out.push(' ');
                }
                self.format_inline_tokens(s, e, indent);
                if let Some(c) = comma
                    && (idx + 1 < items.len()
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(c);
                }
            }
            self.emit_token_text(rbracket);
            return;
        }

        // Multiline vertical array literal.
        self.emit_token_text(lbracket);
        self.emit_trailing_comment(lbracket);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for (idx, &(s, e, comma)) in items.iter().enumerate() {
            let is_last = idx + 1 == items.len();
            self.emit_leading_comments_and_blank(s, item_indent, idx > 0);
            self.start_line(item_indent);
            self.format_expr_range(s, e, item_indent);
            self.emit_list_item_comma_and_trailing(s, e, comma, is_last, item_indent);
            self.push_newline();
        }
        self.emit_leading_comments_and_blank(rbracket, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(rbracket);
    }

    fn format_record_or_block_brace(&mut self, lbrace: usize, rbrace: usize, indent: usize) {
        // Distinguish `{ stmt; ... }` statement block from `Type { field: val, ... }` record literal.
        let has_semi = self
            .find_top_level(lbrace + 1, rbrace, PunctuationKind::Semicolon)
            .is_some();
        if has_semi {
            self.format_inline_brace_block(lbrace, rbrace + 1, indent);
            return;
        }

        let items = self.split_comma_list(lbrace + 1, rbrace);
        if items.is_empty() && !self.range_has_internal_comments(lbrace, rbrace + 1) {
            self.emit_token_text(lbrace);
            self.emit_token_text(rbrace);
            return;
        }

        let flat = self.measure_inline_width(lbrace, rbrace + 1);
        let has_comments = self.range_has_internal_comments(lbrace, rbrace + 1);
        let has_multiline = self.expr_wants_multiline(lbrace + 1, rbrace);
        if !has_comments
            && !has_multiline
            && flat <= self.rules.array_width
            && self.col() + flat <= self.rules.max_width
        {
            self.emit_token_text(lbrace);
            self.out.push(' ');
            for (idx, &(s, e, comma)) in items.iter().enumerate() {
                if idx > 0 {
                    self.out.push(' ');
                }
                self.format_inline_tokens(s, e, indent);
                if let Some(c) = comma
                    && (idx + 1 < items.len()
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(c);
                }
            }
            self.out.push(' ');
            self.emit_token_text(rbrace);
            return;
        }

        // Multiline vertical record literal.
        self.emit_token_text(lbrace);
        self.emit_trailing_comment(lbrace);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for (idx, &(s, e, comma)) in items.iter().enumerate() {
            let is_last = idx + 1 == items.len();
            self.emit_leading_comments_and_blank(s, item_indent, idx > 0);
            self.start_line(item_indent);
            self.format_expr_range(s, e, item_indent);
            self.emit_list_item_comma_and_trailing(s, e, comma, is_last, item_indent);
            self.push_newline();
        }
        self.emit_leading_comments_and_blank(rbrace, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(rbrace);
    }

    fn format_paren_expr(&mut self, lparen: usize, rparen: usize, indent: usize) {
        let items = self.split_comma_list(lparen + 1, rparen);
        let flat = self.measure_inline_width(lparen, rparen + 1);
        let has_comments = self.range_has_internal_comments(lparen, rparen + 1);
        let has_multiline = self.expr_wants_multiline(lparen + 1, rparen);
        if !has_comments && !has_multiline && self.col() + flat <= self.rules.max_width {
            self.emit_token_text(lparen);
            for (idx, &(s, e, comma)) in items.iter().enumerate() {
                if idx > 0 {
                    self.out.push(' ');
                }
                self.format_inline_tokens(s, e, indent);
                if let Some(c) = comma
                    && (idx + 1 < items.len()
                        || !matches!(self.rules.trailing_comma, TrailingComma::Never))
                {
                    self.emit_token_text(c);
                }
            }
            self.emit_token_text(rparen);
            return;
        }

        if items.len() <= 1 && !has_comments && !has_multiline {
            // Single parenthesized expression (like `((a + b))`) — keep compact.
            self.emit_token_text(lparen);
            self.format_expr_range(lparen + 1, rparen, indent);
            self.emit_token_text(rparen);
            return;
        }

        // Multiline vertical call arguments / tuple.
        self.emit_token_text(lparen);
        self.emit_trailing_comment(lparen);
        self.push_newline();
        let item_indent = indent + self.rules.indent_width;
        for (idx, &(s, e, comma)) in items.iter().enumerate() {
            let is_last = idx + 1 == items.len();
            self.emit_leading_comments_and_blank(s, item_indent, idx > 0);
            self.start_line(item_indent);
            self.format_expr_range(s, e, item_indent);
            self.emit_list_item_comma_and_trailing(s, e, comma, is_last, item_indent);
            self.push_newline();
        }
        self.emit_leading_comments_and_blank(rparen, item_indent, false);
        self.start_line(indent);
        self.emit_token_text(rparen);
    }

    fn format_inline_tokens(&mut self, start: usize, end: usize, indent: usize) {
        let mut prev: Option<usize> = None;
        for i in start..end {
            self.emit_token_in_expr(i, prev, indent, i == start);
            prev = Some(i);
        }
    }

    // --- Spacing rules ------------------------------------------------------

    fn needs_space(&self, prev_idx: usize, cur_idx: usize) -> bool {
        let prev = &self.tokens[prev_idx];
        let cur = &self.tokens[cur_idx];

        // Preserve touching `>>` (and touching `>>%`, `>>|`, `>>!`, `>>=`) so
        // Omega's right-shift join rule is never broken.
        if cur.touched_prev
            && prev.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                cur.kind,
                TokenKind::Punctuation(
                    PunctuationKind::Greater
                        | PunctuationKind::Equal
                        | PunctuationKind::Percent
                        | PunctuationKind::Pipe
                        | PunctuationKind::Exclamation
                )
            )
            && self.generic_close[prev_idx].is_none()
        {
            return false;
        }

        // Never glue two punctuation tokens that did not originally touch if
        // their concatenation forms a longer lexeme or comment opener (e.g.
        // `-` + `|` -> `-|`, `+` + `|` -> `+|`, `/` + `*` -> `/*`).
        if !cur.touched_prev && would_glue_punctuation(prev.kind, cur.kind) {
            return true;
        }

        // Preserve module-qualified paths `|alias|::Item`.
        if self.pipe_alias[prev_idx] && self.pipe_alias[cur_idx] {
            return false;
        }
        if self.pipe_alias[prev_idx]
            && cur.kind == TokenKind::Punctuation(PunctuationKind::ColonColon)
        {
            return false;
        }

        // Generic `<` and `>` glue tightly to their owner and contents.
        if self.generic_close[prev_idx].is_some()
            && prev.kind == TokenKind::Punctuation(PunctuationKind::Less)
        {
            return false;
        }
        if self.generic_close[cur_idx].is_some() {
            if cur.kind == TokenKind::Punctuation(PunctuationKind::Less) {
                return false;
            }
            if cur.kind == TokenKind::Punctuation(PunctuationKind::Greater) {
                return false;
            }
        }
        if self.generic_close[prev_idx].is_some()
            && prev.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                cur.kind,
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
        if (prev.kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
            && cur.kind == TokenKind::Punctuation(PunctuationKind::DotDot))
            || (prev.kind == TokenKind::Punctuation(PunctuationKind::DotDot)
                && cur.kind == TokenKind::Punctuation(PunctuationKind::RightBrace))
        {
            return true;
        }

        // Never space after opening delimiters or before closing delimiters / punctuation.
        if matches!(
            prev.kind,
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
            cur.kind,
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
        if prev.kind == TokenKind::Punctuation(PunctuationKind::Minus)
            && self.is_unary_minus(prev_idx)
        {
            return false;
        }

        // Call `f(...)`, index `a[i]`, or machine type `machine(...)`.
        if cur.kind == TokenKind::Punctuation(PunctuationKind::LeftParen) {
            let glues = match prev.kind {
                TokenKind::Identifier => !is_keyword_like_space_before_paren(prev.text),
                TokenKind::Keyword(KeywordKind::Machine) => true,
                TokenKind::Punctuation(
                    PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::Greater,
                ) => true,
                _ => false,
            };
            if glues {
                return false;
            }
        }
        if cur.kind == TokenKind::Punctuation(PunctuationKind::LeftBracket) {
            let glues = match prev.kind {
                TokenKind::Identifier => {
                    // `data Foo [copy]` has a space before `[copy]`; `arr[i]` does not.
                    !(self.is_attribute_bracket(cur_idx)
                        || is_keyword_like_space_before_bracket(prev.text))
                }
                TokenKind::Punctuation(
                    PunctuationKind::RightParen | PunctuationKind::RightBracket,
                ) => true,
                _ => false,
            };
            if glues {
                return false;
            }
        }

        true
    }

    fn is_unary_minus(&self, idx: usize) -> bool {
        if idx == 0 {
            return true;
        }
        let before = &self.tokens[idx - 1];
        // `expr as - Domain` keeps a space around `-`.
        if before.kind == TokenKind::Keyword(KeywordKind::As) {
            return false;
        }
        match before.kind {
            TokenKind::Punctuation(p) => !matches!(
                p,
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::RightBrace
                    | PunctuationKind::Greater
            ),
            TokenKind::Keyword(k) => !matches!(
                k,
                KeywordKind::True | KeywordKind::False | KeywordKind::SelfValue
            ),
            TokenKind::Identifier => matches!(
                before.text,
                "requires" | "ensures" | "in" | "by" | "move" | "old"
            ),
            TokenKind::NumericLiteral(_) | TokenKind::StringLiteral => false,
            TokenKind::Whitespace | TokenKind::Comment(_) => true,
        }
    }

    fn is_attribute_bracket(&self, lbracket: usize) -> bool {
        // `[copy]`, `[linear]`, `[erased]`, `[relevant]` after a declaration name/param.
        if lbracket + 2 < self.tokens.len()
            && self.tokens[lbracket + 2].kind
                == TokenKind::Punctuation(PunctuationKind::RightBracket)
            && self.tokens[lbracket + 1].kind == TokenKind::Identifier
        {
            let tag = self.tokens[lbracket + 1].text;
            if matches!(tag, "copy" | "linear" | "erased" | "relevant") {
                return true;
            }
        }
        false
    }

    // --- Scanning helpers ---------------------------------------------------

    fn is_ident(&self, idx: usize, name: &str) -> bool {
        self.tokens[idx].kind == TokenKind::Identifier && self.tokens[idx].text == name
    }

    fn find_matching_delim(&self, open: usize, limit: usize) -> Option<usize> {
        let (open_p, close_p) = match self.tokens[open].kind {
            TokenKind::Punctuation(PunctuationKind::LeftParen) => {
                (PunctuationKind::LeftParen, PunctuationKind::RightParen)
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => {
                (PunctuationKind::LeftBracket, PunctuationKind::RightBracket)
            }
            TokenKind::Punctuation(PunctuationKind::LeftBrace) => {
                (PunctuationKind::LeftBrace, PunctuationKind::RightBrace)
            }
            _ => return None,
        };
        let mut depth = 0usize;
        for (i, tok) in self.tokens.iter().enumerate().take(limit).skip(open) {
            if tok.kind == TokenKind::Punctuation(open_p) {
                depth += 1;
            } else if tok.kind == TokenKind::Punctuation(close_p) {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
        }
        None
    }

    fn find_top_level(&self, start: usize, end: usize, target: PunctuationKind) -> Option<usize> {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        for (i, tok) in self.tokens.iter().enumerate().take(end).skip(start) {
            if paren == 0
                && bracket == 0
                && brace == 0
                && tok.kind == TokenKind::Punctuation(target)
            {
                return Some(i);
            }
            match tok.kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                _ => {}
            }
        }
        None
    }

    fn is_at_top_level(&self, start: usize, idx: usize) -> bool {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        for tok in self.tokens.iter().take(idx).skip(start) {
            match tok.kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                _ => {}
            }
        }
        paren == 0 && bracket == 0 && brace == 0
    }

    fn find_decl_body_or_semi(&self, start: usize, end: usize) -> Option<usize> {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        for (i, tok) in self.tokens.iter().enumerate().take(end).skip(start) {
            if paren == 0
                && bracket == 0
                && brace == 0
                && matches!(
                    tok.kind,
                    TokenKind::Punctuation(PunctuationKind::LeftBrace | PunctuationKind::Semicolon)
                )
            {
                return Some(i);
            }
            match tok.kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                _ => {}
            }
        }
        None
    }

    fn scan_machine_name_and_generics(&self, start: usize, end: usize) -> usize {
        let mut i = start;
        while i < end {
            match self.tokens[i].kind {
                TokenKind::Punctuation(
                    PunctuationKind::LeftParen
                    | PunctuationKind::LeftBrace
                    | PunctuationKind::Semicolon
                    | PunctuationKind::Arrow,
                ) => break,
                TokenKind::Punctuation(PunctuationKind::Less) => {
                    if let Some(close) = self.generic_close[i] {
                        i = close + 1;
                        continue;
                    }
                    i += 1;
                }
                TokenKind::Identifier if is_machine_clause_keyword(self.tokens[i].text) => break,
                _ => i += 1,
            }
        }
        i
    }

    fn scan_until_clause_start(&self, start: usize, end: usize) -> usize {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut angle = 0usize;
        for i in start..end {
            let kind = self.tokens[i].kind;
            if paren == 0 && bracket == 0 && angle == 0 {
                if self.tokens[i].kind == TokenKind::Identifier
                    && is_machine_clause_keyword(self.tokens[i].text)
                {
                    return i;
                }
                if kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                    || kind == TokenKind::Punctuation(PunctuationKind::Semicolon)
                {
                    return i;
                }
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_close[i].is_some() =>
                {
                    angle += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_close[i].is_some() =>
                {
                    angle = angle.saturating_sub(1)
                }
                _ => {}
            }
        }
        end
    }

    fn split_header_clauses(&self, start: usize, end: usize) -> Vec<(usize, usize)> {
        let mut clauses = Vec::new();
        if start >= end {
            return clauses;
        }
        let mut cur = start;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        let mut angle = 0usize;
        for i in (start + 1)..end {
            let kind = self.tokens[i].kind;
            if paren == 0 && bracket == 0 && brace == 0 && angle == 0 {
                let starts_clause = (kind == TokenKind::Identifier
                    && is_machine_clause_keyword(self.tokens[i].text)
                    && !(self.tokens[i].text == "satisfies"
                        && i > start
                        && self.tokens[i - 1].kind == TokenKind::Identifier))
                    || kind == TokenKind::Punctuation(PunctuationKind::Arrow);
                if starts_clause {
                    // Don't split on `->` inside `terminates by x -> Nat::Descending`.
                    let in_terminates = self.tokens[cur].text == "terminates"
                        && kind == TokenKind::Punctuation(PunctuationKind::Arrow);
                    // Don't split on `reaches` inside a machine-type parameter.
                    if !in_terminates {
                        clauses.push((cur, i));
                        cur = i;
                    }
                }
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_close[i].is_some() =>
                {
                    angle += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_close[i].is_some() =>
                {
                    angle = angle.saturating_sub(1)
                }
                _ => {}
            }
        }
        if cur < end {
            clauses.push((cur, end));
        }
        clauses
    }

    fn find_decl_clause_start(&self, start: usize, end: usize) -> usize {
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut angle = 0usize;
        for i in start..end {
            let kind = self.tokens[i].kind;
            if paren == 0
                && bracket == 0
                && angle == 0
                && kind == TokenKind::Identifier
                && matches!(self.tokens[i].text, "requires" | "ensures" | "access")
            {
                return i;
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_close[i].is_some() =>
                {
                    angle += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_close[i].is_some() =>
                {
                    angle = angle.saturating_sub(1)
                }
                _ => {}
            }
        }
        end
    }

    fn split_decl_clauses(&self, start: usize, end: usize) -> Vec<(usize, usize)> {
        let mut clauses = Vec::new();
        if start >= end {
            return clauses;
        }
        let mut cur = start;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut angle = 0usize;
        for i in (start + 1)..end {
            let kind = self.tokens[i].kind;
            if paren == 0
                && bracket == 0
                && angle == 0
                && kind == TokenKind::Identifier
                && matches!(self.tokens[i].text, "requires" | "ensures" | "access")
            {
                clauses.push((cur, i));
                cur = i;
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_close[i].is_some() =>
                {
                    angle += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_close[i].is_some() =>
                {
                    angle = angle.saturating_sub(1)
                }
                _ => {}
            }
        }
        if cur < end {
            clauses.push((cur, end));
        }
        clauses
    }

    /// Split a comma-separated range into `(item_start, item_end, optional_comma_idx)`.
    fn split_comma_list(&self, start: usize, end: usize) -> Vec<(usize, usize, Option<usize>)> {
        let mut items = Vec::new();
        if start >= end {
            return items;
        }
        let mut cur = start;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        let mut angle = 0usize;
        for i in start..end {
            let kind = self.tokens[i].kind;
            if paren == 0
                && bracket == 0
                && brace == 0
                && angle == 0
                && kind == TokenKind::Punctuation(PunctuationKind::Comma)
            {
                if cur < i {
                    items.push((cur, i, Some(i)));
                }
                cur = i + 1;
                continue;
            }
            match kind {
                TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
                TokenKind::Punctuation(PunctuationKind::RightParen) => {
                    paren = paren.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
                TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                    bracket = bracket.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace += 1,
                TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                    brace = brace.saturating_sub(1)
                }
                TokenKind::Punctuation(PunctuationKind::Less)
                    if self.generic_close[i].is_some() =>
                {
                    angle += 1
                }
                TokenKind::Punctuation(PunctuationKind::Greater)
                    if self.generic_close[i].is_some() =>
                {
                    angle = angle.saturating_sub(1)
                }
                _ => {}
            }
        }
        if cur < end {
            items.push((cur, end, None));
        }
        items
    }

    fn split_transition_arms(
        &self,
        start: usize,
        end: usize,
    ) -> Vec<(usize, usize, Option<usize>)> {
        let mut arms = Vec::new();
        let mut pos = start;
        while pos < end {
            let Some(arrow) = self.find_top_level(pos, end, PunctuationKind::Arrow) else {
                arms.push((pos, end, None));
                break;
            };
            // Check if RHS begins directly with `{ ... }`.
            if arrow + 1 < end
                && self.tokens[arrow + 1].kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
                && let Some(rbrace) = self.find_matching_delim(arrow + 1, end)
            {
                if rbrace + 1 < end
                    && self.tokens[rbrace + 1].kind
                        == TokenKind::Punctuation(PunctuationKind::Comma)
                {
                    arms.push((pos, rbrace + 1, Some(rbrace + 1)));
                    pos = rbrace + 2;
                } else {
                    arms.push((pos, rbrace + 1, None));
                    pos = rbrace + 1;
                }
                continue;
            }
            // Otherwise scan for top-level `,`.
            if let Some(comma) = self.find_top_level(arrow + 1, end, PunctuationKind::Comma) {
                arms.push((pos, comma, Some(comma)));
                pos = comma + 1;
            } else {
                arms.push((pos, end, None));
                break;
            }
        }
        arms
    }

    fn measure_inline_width(&self, start: usize, end: usize) -> usize {
        if start >= end {
            return 0;
        }
        let mut width = 0usize;
        for i in start..end {
            if i > start && self.needs_space(i - 1, i) {
                width += 1;
            }
            for c in &self.tokens[i].inline_comments_before {
                width += c.text.len() + 2;
            }
            width += self.tokens[i].text.len();
        }
        width
    }

    fn range_has_internal_comments(&self, start: usize, end: usize) -> bool {
        for (i, tok) in self.tokens.iter().enumerate().take(end).skip(start) {
            if i > start && !tok.leading_comments.is_empty() {
                return true;
            }
            if i > start && !tok.inline_comments_before.is_empty() {
                return true;
            }
            if i + 1 < end && tok.trailing_comment.is_some() {
                return true;
            }
        }
        false
    }

    fn expr_wants_multiline(&self, start: usize, end: usize) -> bool {
        for (i, tok) in self.tokens.iter().enumerate().take(end).skip(start) {
            if matches!(
                tok.kind,
                TokenKind::Keyword(KeywordKind::Transition | KeywordKind::Match)
            ) {
                return true;
            }
            if i > start && !tok.leading_comments.is_empty() {
                return true;
            }
            if let Some(c) = tok.trailing_comment
                && c.kind == CommentKind::Line
                && i + 1 < end
            {
                return true;
            }
        }
        false
    }
}

fn would_glue_punctuation(prev: TokenKind, cur: TokenKind) -> bool {
    let (TokenKind::Punctuation(a), TokenKind::Punctuation(b)) = (prev, cur) else {
        return false;
    };
    let mut buf = [0u8; 8];
    let a_bytes = a.lexeme().as_bytes();
    let b_bytes = b.lexeme().as_bytes();
    if a_bytes.len() + b_bytes.len() > buf.len() {
        return false;
    }
    buf[..a_bytes.len()].copy_from_slice(a_bytes);
    buf[a_bytes.len()..a_bytes.len() + b_bytes.len()].copy_from_slice(b_bytes);
    let combined = &buf[..a_bytes.len() + b_bytes.len()];
    if combined.starts_with(b"//") || combined.starts_with(b"/*") {
        return true;
    }
    if let Some((matched, _)) = PunctuationKind::matching_prefix(combined) {
        return matched.len() > a_bytes.len();
    }
    false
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

/// Precompute which `|` tokens form module qualifiers `|alias|::`.
fn compute_pipe_aliases(tokens: &[CodeToken<'_>]) -> Vec<bool> {
    let mut flags = vec![false; tokens.len()];
    let mut i = 0usize;
    while i + 3 < tokens.len() {
        if tokens[i].kind == TokenKind::Punctuation(PunctuationKind::Pipe)
            && tokens[i + 1].kind == TokenKind::Identifier
            && tokens[i + 2].kind == TokenKind::Punctuation(PunctuationKind::Pipe)
            && tokens[i + 3].kind == TokenKind::Punctuation(PunctuationKind::ColonColon)
        {
            flags[i] = true;
            flags[i + 1] = true;
            flags[i + 2] = true;
            i += 3;
            continue;
        }
        i += 1;
    }
    flags
}

/// Precompute matching `<` / `>` pairs that represent generic parameter or
/// argument lists (as opposed to comparison operators `<` / `>` or shifts `>>`).
fn compute_generic_brackets(tokens: &[CodeToken<'_>]) -> Vec<Option<usize>> {
    let mut pairs = vec![None; tokens.len()];
    for i in 0..tokens.len() {
        if tokens[i].kind != TokenKind::Punctuation(PunctuationKind::Less) {
            continue;
        }
        if !can_open_generics(tokens, i) {
            continue;
        }
        if let Some(close) = match_generic_close(tokens, i) {
            pairs[i] = Some(close);
            pairs[close] = Some(i);
        }
    }
    pairs
}

fn can_open_generics(tokens: &[CodeToken<'_>], lt_idx: usize) -> bool {
    if lt_idx == 0 {
        return false;
    }
    let prev = &tokens[lt_idx - 1];
    // Turbofish `::<T>`.
    if prev.kind == TokenKind::Punctuation(PunctuationKind::ColonColon) {
        return true;
    }
    // Generic declaration or capitalized type name (`Foo<T>`, `machine bar<T>`, `data Baz<T>`).
    if prev.kind == TokenKind::Identifier {
        let starts_upper = prev
            .text
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase);
        if starts_upper {
            return true;
        }
        // Lowercase generic machine/function name in declaration: `machine foo<T>(...)`.
        if lt_idx >= 2
            && matches!(
                tokens[lt_idx - 2].kind,
                TokenKind::Keyword(KeywordKind::Machine | KeywordKind::Data)
            )
        {
            return true;
        }
    }
    // `machine<T>` / `data<T>` / `domain<T>`.
    matches!(
        prev.kind,
        TokenKind::Keyword(KeywordKind::Machine | KeywordKind::Data)
    ) || (prev.kind == TokenKind::Identifier && prev.text == "domain")
}

fn match_generic_close(tokens: &[CodeToken<'_>], lt_idx: usize) -> Option<usize> {
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for i in lt_idx..tokens.len() {
        let kind = tokens[i].kind;
        match kind {
            TokenKind::Punctuation(PunctuationKind::LeftParen) => paren += 1,
            TokenKind::Punctuation(PunctuationKind::RightParen) => {
                if paren == 0 {
                    return None;
                }
                paren -= 1;
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket += 1,
            TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                if bracket == 0 {
                    return None;
                }
                bracket -= 1;
            }
            TokenKind::Punctuation(
                PunctuationKind::LeftBrace
                | PunctuationKind::RightBrace
                | PunctuationKind::Semicolon,
            ) if paren == 0 && bracket == 0 => {
                return None;
            }
            TokenKind::Punctuation(
                PunctuationKind::AndAnd
                | PunctuationKind::PipePipe
                | PunctuationKind::EqualEqual
                | PunctuationKind::ExclamationEqual
                | PunctuationKind::LessEqual
                | PunctuationKind::GreaterEqual,
            ) if paren == 0 && bracket == 0 => {
                return None;
            }
            TokenKind::Punctuation(PunctuationKind::Less) if paren == 0 && bracket == 0 => {
                angle += 1;
            }
            TokenKind::Punctuation(PunctuationKind::Greater) if paren == 0 && bracket == 0 => {
                angle -= 1;
                if angle == 0 {
                    // Confirm a plausible token follows the closing `>`.
                    return if valid_after_generic_close(tokens, i) {
                        Some(i)
                    } else {
                        None
                    };
                }
            }
            _ => {}
        }
    }
    None
}

fn valid_after_generic_close(tokens: &[CodeToken<'_>], gt_idx: usize) -> bool {
    let Some(next) = tokens.get(gt_idx + 1) else {
        return true;
    };
    match next.kind {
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
                next.text,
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
            ) || next
                .text
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase)
        }
        _ => false,
    }
}
