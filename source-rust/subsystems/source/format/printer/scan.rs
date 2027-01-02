// Delimiter/generic bracket matching, range scanning, and inline width measurement.

use super::super::stream::CodeToken;
use super::Printer;
use source_syntax::tokens::{CommentKind, KeywordKind, PunctuationKind, TokenKind};

impl<'a> Printer<'a> {
    // --- Scanning helpers ---------------------------------------------------

    pub(super) fn is_identifier_named(&self, token_index: usize, identifier_name: &str) -> bool {
        self.tokens[token_index].kind == TokenKind::Identifier
            && self.tokens[token_index].text == identifier_name
    }

    #[inline]
    pub(super) fn find_matching_closing_delimiter(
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

    pub(super) fn find_top_level_punctuation(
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

    pub(super) fn has_top_level_identifier(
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

    pub(super) fn find_machine_header_end(
        &self,
        declaration_start_token_index: usize,
        item_token_limit_index: usize,
    ) -> Option<usize> {
        self.find_declaration_header_end(
            declaration_start_token_index,
            item_token_limit_index,
            true,
        )
    }

    pub(super) fn find_declaration_body_or_semicolon(
        &self,
        declaration_start_token_index: usize,
        item_token_limit_index: usize,
    ) -> Option<usize> {
        self.find_declaration_header_end(
            declaration_start_token_index,
            item_token_limit_index,
            false,
        )
    }

    fn find_declaration_header_end(
        &self,
        declaration_start_token_index: usize,
        item_token_limit_index: usize,
        stop_at_equal: bool,
    ) -> Option<usize> {
        let mut scan_token_index = declaration_start_token_index;
        let mut parenthesis_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        let mut pending_control_brace = false;
        while scan_token_index < item_token_limit_index {
            let token_kind = self.tokens[scan_token_index].kind;
            if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                if token_kind == TokenKind::Punctuation(PunctuationKind::Semicolon)
                    || (stop_at_equal
                        && token_kind == TokenKind::Punctuation(PunctuationKind::Equal))
                {
                    return Some(scan_token_index);
                }
                if token_kind == TokenKind::Punctuation(PunctuationKind::LeftBrace) {
                    let one_based_closing_token_index =
                        self.matching_delimiter_indexes[scan_token_index];
                    if one_based_closing_token_index != 0 {
                        let closing_token_index = (one_based_closing_token_index - 1) as usize;
                        if closing_token_index < item_token_limit_index {
                            let preceded_by_arrow = scan_token_index
                                > declaration_start_token_index
                                && self.tokens[scan_token_index - 1].kind
                                    == TokenKind::Punctuation(PunctuationKind::Arrow);
                            let followed_by_clause_continuation = closing_token_index + 1
                                < item_token_limit_index
                                && is_header_clause_brace_continuation(
                                    self.tokens[closing_token_index + 1].kind,
                                    self.tokens[closing_token_index + 1].text,
                                );
                            if pending_control_brace
                                || preceded_by_arrow
                                || followed_by_clause_continuation
                            {
                                pending_control_brace = false;
                                scan_token_index = closing_token_index + 1;
                                continue;
                            }
                        }
                    }
                    return Some(scan_token_index);
                }
                if matches!(
                    token_kind,
                    TokenKind::Keyword(KeywordKind::Match | KeywordKind::Transition)
                ) {
                    pending_control_brace = true;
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

    pub(super) fn scan_machine_name_and_generics(
        &self,
        name_start_token_index: usize,
        declaration_limit_token_index: usize,
    ) -> usize {
        let mut scan_token_index = name_start_token_index;
        while scan_token_index < declaration_limit_token_index {
            // Contextual words such as registers can also name a machine.
            let expects_name = scan_token_index == name_start_token_index
                || self.tokens[scan_token_index - 1].kind
                    == TokenKind::Punctuation(PunctuationKind::ColonColon);
            match self.tokens[scan_token_index].kind {
                TokenKind::Punctuation(
                    PunctuationKind::LeftParen
                    | PunctuationKind::LeftBrace
                    | PunctuationKind::Semicolon
                    | PunctuationKind::Arrow
                    | PunctuationKind::Equal,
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
                    if !expects_name
                        && is_machine_clause_keyword(self.tokens[scan_token_index].text) =>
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

    pub(super) fn scan_to_machine_clause_or_header_end(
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

    pub(super) fn collect_machine_clause_ranges(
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
                    // Don't split on `->` inside `terminates by x -> Nat::Descending`
                    // or outcome-specific `ensures Outcome::Success -> { ... }`.
                    let is_termination_order_arrow = self.tokens[clause_start_token_index].text
                        == "terminates"
                        && token_kind == TokenKind::Punctuation(PunctuationKind::Arrow);
                    let is_outcome_ensures_arrow = self.tokens[clause_start_token_index].text
                        == "ensures"
                        && token_kind == TokenKind::Punctuation(PunctuationKind::Arrow)
                        && scan_token_index + 1 < header_token_limit_index
                        && self.tokens[scan_token_index + 1].kind
                            == TokenKind::Punctuation(PunctuationKind::LeftBrace);
                    // Don't split on `reaches` inside a machine-type parameter.
                    if !is_termination_order_arrow && !is_outcome_ensures_arrow {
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

    pub(super) fn find_first_declaration_clause(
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

    pub(super) fn collect_declaration_clause_ranges(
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
    pub(super) fn collect_comma_separated_item_ranges(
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

    pub(super) fn collect_transition_arm_ranges(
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

    pub(super) fn measure_inline_byte_width(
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

    pub(super) fn token_range_has_internal_comments(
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

    pub(super) fn expression_requires_multiline_layout(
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

pub(super) fn is_machine_clause_keyword(text: &str) -> bool {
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
            | "verbatim"
            | "outcomes"
            | "selectors"
            | "where"
    )
}

/// Precompute 1-based matching delimiter indices for `( )`, `[ ]`, `{ }` in O(N),
/// and record candidate generic-list opening `<` indices in the same pass.
pub(super) fn compute_matching_delimiter_indexes(tokens: &[CodeToken<'_>]) -> (Vec<u32>, Vec<u32>) {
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
pub(super) fn compute_matching_generic_bracket_indexes(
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

pub(super) fn can_start_generic_list(tokens: &[CodeToken<'_>], opening_angle_index: usize) -> bool {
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

pub(super) fn is_preceded_by_declaration_keyword(
    tokens: &[CodeToken<'_>],
    name_token_index: usize,
) -> bool {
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

pub(super) fn find_generic_closing_angle_bracket(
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

pub(super) fn has_valid_token_after_generic_close(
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
            | PunctuationKind::EqualEqual
            | PunctuationKind::ExclamationEqual
            | PunctuationKind::Arrow
            | PunctuationKind::Plus
            | PunctuationKind::Ampersand
            | PunctuationKind::AndAnd
            | PunctuationKind::PipePipe,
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

pub(super) fn is_header_clause_brace_continuation(kind: TokenKind, text: &str) -> bool {
    match kind {
        TokenKind::Punctuation(
            PunctuationKind::Semicolon
            | PunctuationKind::Comma
            | PunctuationKind::Dot
            | PunctuationKind::LeftBracket
            | PunctuationKind::EqualEqual
            | PunctuationKind::ExclamationEqual
            | PunctuationKind::Less
            | PunctuationKind::LessEqual
            | PunctuationKind::Greater
            | PunctuationKind::GreaterEqual
            | PunctuationKind::AndAnd
            | PunctuationKind::PipePipe
            | PunctuationKind::Plus
            | PunctuationKind::Minus
            | PunctuationKind::Asterisk
            | PunctuationKind::Slash
            | PunctuationKind::Percent
            | PunctuationKind::Ampersand
            | PunctuationKind::Pipe
            | PunctuationKind::Caret,
        ) => true,
        TokenKind::Keyword(KeywordKind::As) => true,
        TokenKind::Identifier => text == "in",
        TokenKind::NumericLiteral(_)
        | TokenKind::StringLiteral
        | TokenKind::Keyword(_)
        | TokenKind::Punctuation(_)
        | TokenKind::Whitespace
        | TokenKind::Comment(_) => false,
    }
}
