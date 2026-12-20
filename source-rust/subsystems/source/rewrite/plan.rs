// Token-exact, comment-preserving byte-span planner and O(N) edit applier for `omega source rewrite`.

use super::rules::RewriteRule;
use source_syntax::Span;
use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind};

/// Exact authored construct targeted for removal by a semantic rewrite rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RewriteTarget {
    /// Remove redundant `suspends`/`suspends?` and/or `blocks`/`blocks?` prefix
    /// acknowledgements immediately before the call expression at `call_span`.
    CallMarker {
        call_span: Span,
        strip_suspend: bool,
        strip_block: bool,
    },
    /// Remove `terminates?` from the machine header starting at `machine_span`.
    MachineTerminatesOptOut { machine_span: Span },
    /// Remove `suspends?` anchored at `keyword_span`.
    MachineSuspendsOptOut { keyword_span: Span },
    /// Remove `blocks?` anchored at `keyword_span`.
    MachineBlocksOptOut { keyword_span: Span },
    /// Remove `crashes? <Cause> [route guard...]` anchored at `keyword_span`.
    MachineCrashesOptOut { keyword_span: Span },
    /// Remove `invokes <handler>` anchored at `clause_span` (may cover either
    /// `invokes` or the handler target immediately following `invokes`).
    MachineInvokesClause { clause_span: Span },
}

/// One semantic finding to convert into a concrete source span edit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteCandidate {
    pub rule: RewriteRule,
    pub target: RewriteTarget,
    pub description: String,
}

/// One concrete, validated byte-span edit in a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedEdit {
    pub span: Span,          // Exact byte range in the original source to replace.
    pub replacement: String, // Replacement text (empty for pure deletions).
    pub rule: RewriteRule,
    pub description: String,
    pub line: usize, // 1-based line of the authored construct before line-expansion.
    pub column: usize, // 1-based byte column of the authored construct before line-expansion.
}

#[derive(Clone, Copy)]
struct CodeTok<'a> {
    kind: TokenKind,
    text: &'a str,
    span: Span,
}

/// Plan exact, non-overlapping byte-span edits for one source file.
///
/// Preserves all comments and untouched text. Rejects ambiguous, missing, or
/// conflicting edits rather than guessing.
pub fn plan_file_edits(
    source: &str,
    candidates: &[RewriteCandidate],
) -> Result<Vec<PlannedEdit>, String> {
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    let parsed = source_syntax::parse_text(source)
        .map_err(|error| format!("cannot re-parse source for rewrite planning: {error:?}"))?;

    let mut code_tokens = Vec::with_capacity(parsed.tokens.len() / 2 + 1);
    for tok in parsed.tokens.iter() {
        if !matches!(tok.kind, TokenKind::Whitespace | TokenKind::Comment(_)) {
            code_tokens.push(CodeTok {
                kind: tok.kind,
                text: &source[tok.span.start..tok.span.end],
                span: tok.span,
            });
        }
    }

    let mut line_lookup = LineLookup::new(source);
    let mut edits = Vec::with_capacity(candidates.len());
    let mut marker_spans = Vec::new();
    for candidate in candidates {
        match &candidate.target {
            RewriteTarget::CallMarker {
                call_span,
                strip_suspend,
                strip_block,
            } => {
                resolve_call_marker_spans(
                    source,
                    &code_tokens,
                    *call_span,
                    *strip_suspend,
                    *strip_block,
                    &mut marker_spans,
                )?;
                for &deletion_span in &marker_spans {
                    let (line, column) = line_lookup.line_and_column(deletion_span.start);
                    edits.push(PlannedEdit {
                        span: deletion_span,
                        replacement: String::new(),
                        rule: candidate.rule,
                        description: candidate.description.clone(),
                        line,
                        column,
                    });
                }
            }
            RewriteTarget::MachineTerminatesOptOut { machine_span } => {
                let raw_span = resolve_terminates_opt_out(&code_tokens, *machine_span)?;
                let deletion_span = expand_clause_deletion_span(source, raw_span);
                let (line, column) = line_lookup.line_and_column(raw_span.start);
                edits.push(PlannedEdit {
                    span: deletion_span,
                    replacement: String::new(),
                    rule: candidate.rule,
                    description: candidate.description.clone(),
                    line,
                    column,
                });
            }
            RewriteTarget::MachineSuspendsOptOut { keyword_span } => {
                let raw_span = resolve_keyword_question(&code_tokens, *keyword_span, "suspends")?;
                let deletion_span = expand_clause_deletion_span(source, raw_span);
                let (line, column) = line_lookup.line_and_column(raw_span.start);
                edits.push(PlannedEdit {
                    span: deletion_span,
                    replacement: String::new(),
                    rule: candidate.rule,
                    description: candidate.description.clone(),
                    line,
                    column,
                });
            }
            RewriteTarget::MachineBlocksOptOut { keyword_span } => {
                let raw_span = resolve_keyword_question(&code_tokens, *keyword_span, "blocks")?;
                let deletion_span = expand_clause_deletion_span(source, raw_span);
                let (line, column) = line_lookup.line_and_column(raw_span.start);
                edits.push(PlannedEdit {
                    span: deletion_span,
                    replacement: String::new(),
                    rule: candidate.rule,
                    description: candidate.description.clone(),
                    line,
                    column,
                });
            }
            RewriteTarget::MachineCrashesOptOut { keyword_span } => {
                let raw_span = resolve_crashes_opt_out(&code_tokens, *keyword_span)?;
                let deletion_span = expand_clause_deletion_span(source, raw_span);
                let (line, column) = line_lookup.line_and_column(raw_span.start);
                edits.push(PlannedEdit {
                    span: deletion_span,
                    replacement: String::new(),
                    rule: candidate.rule,
                    description: candidate.description.clone(),
                    line,
                    column,
                });
            }
            RewriteTarget::MachineInvokesClause { clause_span } => {
                let raw_span = resolve_invokes_clause(&code_tokens, *clause_span)?;
                let deletion_span = expand_clause_deletion_span(source, raw_span);
                let (line, column) = line_lookup.line_and_column(raw_span.start);
                edits.push(PlannedEdit {
                    span: deletion_span,
                    replacement: String::new(),
                    rule: candidate.rule,
                    description: candidate.description.clone(),
                    line,
                    column,
                });
            }
        }
    }

    // Deduplicate identical byte edits (e.g. if multiple analysis views reported
    // the exact same span) and reject any partial overlap.
    if edits.len() > 1 {
        let already_sorted = edits.windows(2).all(|pair| {
            (pair[0].span.start, pair[0].span.end) <= (pair[1].span.start, pair[1].span.end)
        });
        if !already_sorted {
            edits.sort_by_key(|edit| (edit.span.start, edit.span.end));
        }
        edits.dedup_by(|left_edit, right_edit| {
            left_edit.span == right_edit.span && left_edit.replacement == right_edit.replacement
        });
        for pair in edits.windows(2) {
            if pair[0].span.end > pair[1].span.start {
                return Err(format!(
                    "conflicting rewrite edits at bytes {}..{} and {}..{}",
                    pair[0].span.start, pair[0].span.end, pair[1].span.start, pair[1].span.end
                ));
            }
        }
    }
    Ok(edits)
}

// Pre-validates bounds, strict non-overlap, and UTF-8 char boundaries while computing the
// exact output byte length so we allocate the destination `String` once.
pub fn apply_edits(source: &str, edits: &[PlannedEdit]) -> Result<String, String> {
    if edits.is_empty() {
        return Ok(source.to_owned());
    }
    let mut output_length = source.len();
    let mut previous_end = 0usize;
    for edit in edits {
        if edit.span.end > source.len() || edit.span.start > edit.span.end {
            return Err(format!(
                "rewrite edit span {}..{} is out of bounds for source length {}",
                edit.span.start,
                edit.span.end,
                source.len()
            ));
        }
        if edit.span.start < previous_end {
            return Err(format!(
                "rewrite edit span {}..{} overlaps or precedes prior end {previous_end}",
                edit.span.start, edit.span.end
            ));
        }
        if !source.is_char_boundary(edit.span.start) || !source.is_char_boundary(edit.span.end) {
            return Err(format!(
                "rewrite edit span {}..{} is not on a UTF-8 character boundary",
                edit.span.start, edit.span.end
            ));
        }
        output_length = output_length - (edit.span.end - edit.span.start) + edit.replacement.len();
        previous_end = edit.span.end;
    }

    let mut rewritten_source = String::with_capacity(output_length);
    let mut source_cursor = 0usize;
    for edit in edits {
        rewritten_source.push_str(&source[source_cursor..edit.span.start]);
        rewritten_source.push_str(&edit.replacement);
        source_cursor = edit.span.end;
    }
    rewritten_source.push_str(&source[source_cursor..]);
    Ok(rewritten_source)
}

// Tracks a monotonic forward cursor so candidates arriving in source order pay O(N) total
// scan with zero allocation; lazily builds `starts` only when a lookup moves backward.
struct LineLookup<'a> {
    source: &'a str,
    starts: Option<Vec<usize>>, // Populated on first backward lookup; `starts[i]` is byte offset of line `i + 1`.
    cursor_offset: usize,
    cursor_line: usize,
    cursor_line_start: usize,
}

impl<'a> LineLookup<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            starts: None,
            cursor_offset: 0,
            cursor_line: 1,
            cursor_line_start: 0,
        }
    }

    fn line_and_column(&mut self, byte_offset: usize) -> (usize, usize) {
        let clamped_offset = byte_offset.min(self.source.len());
        if let Some(line_starts) = self.starts.as_deref() {
            return source_line_and_column_from_starts(
                line_starts,
                self.source.len(),
                clamped_offset,
            );
        }
        if clamped_offset >= self.cursor_offset {
            let slice = &self.source.as_bytes()[self.cursor_offset..clamped_offset];
            for (delta, &byte_value) in slice.iter().enumerate() {
                if byte_value == b'\n' {
                    self.cursor_line += 1;
                    self.cursor_line_start = self.cursor_offset + delta + 1;
                }
            }
            self.cursor_offset = clamped_offset;
            return (
                self.cursor_line,
                1 + (clamped_offset - self.cursor_line_start),
            );
        }
        let line_starts = self
            .starts
            .get_or_insert_with(|| compute_line_starts(self.source));
        source_line_and_column_from_starts(line_starts, self.source.len(), clamped_offset)
    }
}

fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut line_starts = Vec::with_capacity(source.len() / 32 + 2);
    line_starts.push(0);
    for (byte_index, &byte_value) in source.as_bytes().iter().enumerate() {
        if byte_value == b'\n' {
            line_starts.push(byte_index + 1);
        }
    }
    line_starts
}

fn source_line_and_column_from_starts(
    line_starts: &[usize],
    source_length: usize,
    byte_offset: usize,
) -> (usize, usize) {
    let clamped_offset = byte_offset.min(source_length);
    let line_number = line_start_upper_bound(line_starts, clamped_offset);
    let line_start = line_starts[line_number.saturating_sub(1)];
    let column_number = 1 + (clamped_offset - line_start);
    (line_number.max(1), column_number)
}

fn line_start_upper_bound(line_starts: &[usize], clamped_offset: usize) -> usize {
    let Some((&first, rest)) = line_starts.split_first() else {
        return 0;
    };
    if first > clamped_offset {
        return 0;
    }
    let Some((&last, middle)) = rest.split_last() else {
        return 1;
    };
    if last <= clamped_offset {
        return line_starts.len();
    }
    1 + middle.partition_point(|&line_start| line_start <= clamped_offset)
}

fn token_lower_bound(tokens: &[CodeTok<'_>], target_start: usize) -> usize {
    let Some((first, rest)) = tokens.split_first() else {
        return 0;
    };
    if first.span.start >= target_start {
        return 0;
    }
    let Some((last, middle)) = rest.split_last() else {
        return 1;
    };
    if last.span.start < target_start {
        return tokens.len();
    }
    1 + middle.partition_point(|token| token.span.start < target_start)
}

fn token_index_at_start(tokens: &[CodeTok<'_>], target_start: usize) -> Option<usize> {
    let index = token_lower_bound(tokens, target_start);
    (index < tokens.len() && tokens[index].span.start == target_start).then_some(index)
}

fn is_ident(tok: CodeTok<'_>, name: &str) -> bool {
    tok.kind == TokenKind::Identifier && tok.text == name
}

fn is_punct(tok: CodeTok<'_>, kind: PunctuationKind) -> bool {
    tok.kind == TokenKind::Punctuation(kind)
}

fn clause_word_is_an_operand(tokens: &[CodeTok<'_>], token_index: usize) -> bool {
    let Some(&next) = tokens.get(token_index + 1) else {
        return false;
    };
    if next.kind == TokenKind::Keyword(KeywordKind::As)
        || (next.kind == TokenKind::Identifier && next.text == "in")
    {
        return true;
    }
    let TokenKind::Punctuation(punctuation) = next.kind else {
        return false;
    };
    if punctuation == PunctuationKind::Question {
        return false;
    }
    if punctuation == PunctuationKind::LessEqual && tokens[token_index].text == "reaches" {
        return false;
    }
    matches!(
        punctuation,
        PunctuationKind::Dot
            | PunctuationKind::LeftBracket
            | PunctuationKind::Comma
            | PunctuationKind::EqualEqual
            | PunctuationKind::ExclamationEqual
            | PunctuationKind::Less
            | PunctuationKind::LessEqual
            | PunctuationKind::Greater
            | PunctuationKind::GreaterEqual
            | PunctuationKind::Plus
            | PunctuationKind::Minus
            | PunctuationKind::Asterisk
            | PunctuationKind::Slash
            | PunctuationKind::Percent
            | PunctuationKind::AndAnd
            | PunctuationKind::PipePipe
    )
}

fn is_stack_demand_clause_start(tokens: &[CodeTok<'_>], token_index: usize) -> bool {
    let tok = tokens[token_index];
    if !is_ident(tok, "stack") {
        return false;
    }
    let Some(&size_tok) = tokens.get(token_index + 1) else {
        return false;
    };
    let Some(&unit_tok) = tokens.get(token_index + 2) else {
        return false;
    };
    matches!(size_tok.kind, TokenKind::NumericLiteral(_)) && is_ident(unit_tok, "bytes")
}

fn is_header_clause_start(tokens: &[CodeTok<'_>], token_index: usize) -> bool {
    let tok = tokens[token_index];
    if tok.kind != TokenKind::Identifier {
        return false;
    }
    match tok.text {
        "requires" | "ensures" | "satisfies" | "same_stack" | "registers" | "clobbers"
        | "outcomes" | "selectors" | "where" => true,
        "stack" => is_stack_demand_clause_start(tokens, token_index),
        "reaches" | "invokes" | "terminates" | "crashes" | "blocks" | "suspends" => {
            !clause_word_is_an_operand(tokens, token_index)
        }
        _ => false,
    }
}

/// Resolve `suspends`/`suspends?` and/or `blocks`/`blocks?` prefix tokens
/// attached immediately before (or at the start of) `call_span` into `deletions`.
fn resolve_call_marker_spans(
    source: &str,
    tokens: &[CodeTok<'_>],
    call_span: Span,
    strip_suspend: bool,
    strip_block: bool,
    deletions: &mut Vec<Span>,
) -> Result<(), String> {
    // In Omega, the call expression's span may start AT the acknowledgement
    // prefix (`suspends? foo()`) OR at the callee (`foo()`), so inspect both
    // tokens inside the start of `call_span` and tokens immediately preceding it.
    let call_start_token_index = token_lower_bound(tokens, call_span.start);
    deletions.clear();
    let mut found_any_marker = false;

    // 1. Scan forward from `call_start_token_index` for leading acknowledgement prefixes inside `call_span`.
    let mut token_index = call_start_token_index;
    while token_index < tokens.len() && tokens[token_index].span.start < call_span.end {
        if is_ident(tokens[token_index], "suspends") || is_ident(tokens[token_index], "blocks") {
            let is_suspend = tokens[token_index].text == "suspends";
            let marker_end_index = if token_index + 1 < tokens.len()
                && is_punct(tokens[token_index + 1], PunctuationKind::Question)
                && tokens[token_index + 1].span.start == tokens[token_index].span.end
            {
                token_index + 1
            } else {
                token_index
            };
            found_any_marker = true;
            if (is_suspend && strip_suspend) || (!is_suspend && strip_block) {
                let raw = Span {
                    start: tokens[token_index].span.start,
                    end: tokens[marker_end_index].span.end,
                };
                deletions.push(expand_inline_prefix_deletion(source, raw));
            }
            token_index = marker_end_index + 1;
        } else {
            break;
        }
    }

    // 2. If none were inside `call_span`, scan backward immediately before `call_start_token_index`.
    if !found_any_marker {
        let mut backward_token_index = call_start_token_index;
        while backward_token_index > 0 {
            let previous_token_index = backward_token_index - 1;
            let (marker_start_index, marker_end_index, is_suspend) =
                if is_punct(tokens[previous_token_index], PunctuationKind::Question)
                    && previous_token_index > 0
                    && (is_ident(tokens[previous_token_index - 1], "suspends")
                        || is_ident(tokens[previous_token_index - 1], "blocks"))
                    && tokens[previous_token_index].span.start
                        == tokens[previous_token_index - 1].span.end
                {
                    let is_suspend = tokens[previous_token_index - 1].text == "suspends";
                    backward_token_index = previous_token_index - 1;
                    (previous_token_index - 1, previous_token_index, is_suspend)
                } else if is_ident(tokens[previous_token_index], "suspends")
                    || is_ident(tokens[previous_token_index], "blocks")
                {
                    let is_suspend = tokens[previous_token_index].text == "suspends";
                    backward_token_index = previous_token_index;
                    (previous_token_index, previous_token_index, is_suspend)
                } else {
                    break;
                };
            if (is_suspend && strip_suspend) || (!is_suspend && strip_block) {
                let raw = Span {
                    start: tokens[marker_start_index].span.start,
                    end: tokens[marker_end_index].span.end,
                };
                deletions.push(expand_inline_prefix_deletion(source, raw));
            }
        }
        deletions.reverse();
    }

    if deletions.is_empty() {
        return Err(format!(
            "cannot locate requested call-site acknowledgement marker around bytes {}..{}",
            call_span.start, call_span.end
        ));
    }
    Ok(())
}

/// Delete a prefix marker token (`suspends? `, `blocks `) and any horizontal
/// spaces immediately after it without touching comments or newlines.
fn expand_inline_prefix_deletion(source: &str, raw: Span) -> Span {
    let bytes = source.as_bytes();
    let mut end = raw.end;
    while end < bytes.len() && matches!(bytes[end], b' ' | b'\t') {
        end += 1;
    }
    Span {
        start: raw.start,
        end,
    }
}

/// Resolve `terminates?` inside a machine header starting at or before `machine_span`.
fn resolve_terminates_opt_out(tokens: &[CodeTok<'_>], machine_span: Span) -> Result<Span, String> {
    let header_start_index = find_machine_header_start(tokens, machine_span)?;
    let header_end_index = find_machine_header_end(tokens, header_start_index);

    let mut parenthesis_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut terminates_span = None;
    for token_index in header_start_index..header_end_index {
        match tokens[token_index].kind {
            TokenKind::Punctuation(PunctuationKind::LeftParen) => parenthesis_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightParen) => {
                parenthesis_depth = parenthesis_depth.saturating_sub(1)
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                bracket_depth = bracket_depth.saturating_sub(1)
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
        if parenthesis_depth == 0
            && bracket_depth == 0
            && is_ident(tokens[token_index], "terminates")
            && token_index + 1 < header_end_index
            && is_punct(tokens[token_index + 1], PunctuationKind::Question)
        {
            if terminates_span.is_some() {
                return Err(format!(
                    "ambiguous multiple `terminates?` clauses in machine header at bytes {}..{}",
                    machine_span.start, machine_span.end
                ));
            }
            terminates_span = Some(Span {
                start: tokens[token_index].span.start,
                end: tokens[token_index + 1].span.end,
            });
        }
    }
    terminates_span.ok_or_else(|| {
        format!(
            "cannot locate `terminates?` clause in machine header at bytes {}..{}",
            machine_span.start, machine_span.end
        )
    })
}

// Bare `blocks`/`suspends` without `?` declares a guaranteed effect contract, not an opt-out,
// so we refuse to strip it rather than silently changing machine semantics.
fn resolve_keyword_question(
    tokens: &[CodeTok<'_>],
    keyword_span: Span,
    keyword: &str,
) -> Result<Span, String> {
    let keyword_index = token_index_at_start(tokens, keyword_span.start)
        .filter(|&token_index| is_ident(tokens[token_index], keyword))
        .ok_or_else(|| {
            format!(
                "cannot locate `{keyword}?` keyword at bytes {}..{}",
                keyword_span.start, keyword_span.end
            )
        })?;
    if keyword_index + 1 >= tokens.len()
        || !is_punct(tokens[keyword_index + 1], PunctuationKind::Question)
    {
        return Err(format!(
            "refusing to strip guaranteed `{keyword}` clause (missing `?`) at bytes {}..{}",
            keyword_span.start, keyword_span.end
        ));
    }
    Ok(Span {
        start: tokens[keyword_index].span.start,
        end: tokens[keyword_index + 1].span.end,
    })
}

/// Resolve `crashes? <Cause> [route guards...]` anchored at `keyword_span`.
fn resolve_crashes_opt_out(tokens: &[CodeTok<'_>], keyword_span: Span) -> Result<Span, String> {
    let crashes_keyword_index = token_index_at_start(tokens, keyword_span.start)
        .filter(|&token_index| is_ident(tokens[token_index], "crashes"))
        .ok_or_else(|| {
            format!(
                "cannot locate `crashes?` keyword at bytes {}..{}",
                keyword_span.start, keyword_span.end
            )
        })?;
    if crashes_keyword_index + 1 >= tokens.len()
        || !is_punct(tokens[crashes_keyword_index + 1], PunctuationKind::Question)
    {
        return Err(format!(
            "refusing to strip guaranteed `crashes` clause (missing `?`) at bytes {}..{}",
            keyword_span.start, keyword_span.end
        ));
    }
    let clause_end_index = scan_header_clause_end(tokens, crashes_keyword_index + 2);
    if clause_end_index <= crashes_keyword_index + 2 {
        return Err(format!(
            "malformed `crashes?` clause at bytes {}..{}",
            keyword_span.start, keyword_span.end
        ));
    }
    Ok(Span {
        start: tokens[crashes_keyword_index].span.start,
        end: tokens[clause_end_index - 1].span.end,
    })
}

/// Resolve `invokes <handler>` anchored at `clause_span` (either on `invokes` or on `<handler>`).
fn resolve_invokes_clause(tokens: &[CodeTok<'_>], clause_span: Span) -> Result<Span, String> {
    let clause_anchor_index = token_lower_bound(tokens, clause_span.start);
    let invokes_keyword_index =
        if clause_anchor_index < tokens.len() && is_ident(tokens[clause_anchor_index], "invokes") {
            clause_anchor_index
        } else if clause_anchor_index > 0 && is_ident(tokens[clause_anchor_index - 1], "invokes") {
            clause_anchor_index - 1
        } else {
            return Err(format!(
                "cannot locate `invokes` keyword for clause at bytes {}..{}",
                clause_span.start, clause_span.end
            ));
        };
    let clause_end_index = scan_header_clause_end(tokens, invokes_keyword_index + 1);
    if clause_end_index <= invokes_keyword_index + 1 {
        return Err(format!(
            "malformed `invokes` clause at bytes {}..{}",
            clause_span.start, clause_span.end
        ));
    }
    Ok(Span {
        start: tokens[invokes_keyword_index].span.start,
        end: tokens[clause_end_index - 1].span.end,
    })
}

fn find_machine_header_start(tokens: &[CodeTok<'_>], machine_span: Span) -> Result<usize, String> {
    let anchor_token_index = token_lower_bound(tokens, machine_span.start);
    // `machine_span` may point to the machine's name identifier OR to the `machine` keyword.
    if anchor_token_index < tokens.len()
        && tokens[anchor_token_index].kind == TokenKind::Keyword(KeywordKind::Machine)
    {
        return Ok(anchor_token_index);
    }
    // Search backward a few tokens for `machine` keyword (handles name span or modifiers).
    let search_from = anchor_token_index.saturating_sub(8);
    for token_index in (search_from..anchor_token_index.min(tokens.len())).rev() {
        if tokens[token_index].kind == TokenKind::Keyword(KeywordKind::Machine) {
            return Ok(token_index);
        }
    }
    // Or forward a few tokens if `machine_span` started at `public`/`boundary`.
    let search_to = (anchor_token_index + 4).min(tokens.len());
    for (token_index, token) in tokens
        .iter()
        .enumerate()
        .take(search_to)
        .skip(anchor_token_index)
    {
        if token.kind == TokenKind::Keyword(KeywordKind::Machine) {
            return Ok(token_index);
        }
    }
    Err(format!(
        "cannot locate `machine` header around bytes {}..{}",
        machine_span.start, machine_span.end
    ))
}

fn find_machine_header_end(tokens: &[CodeTok<'_>], header_start_index: usize) -> usize {
    let mut parenthesis_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    for (token_index, token) in tokens.iter().enumerate().skip(header_start_index) {
        if parenthesis_depth == 0
            && bracket_depth == 0
            && brace_depth == 0
            && (is_punct(*token, PunctuationKind::LeftBrace)
                || is_punct(*token, PunctuationKind::Semicolon))
        {
            return token_index;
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
    }
    tokens.len()
}

/// Scan forward from the first token of a header clause's payload until the next
/// top-level header clause keyword, `{`, or `;`.
fn scan_header_clause_end(tokens: &[CodeTok<'_>], payload_start_index: usize) -> usize {
    let mut parenthesis_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    for (token_index, token) in tokens.iter().enumerate().skip(payload_start_index) {
        if parenthesis_depth == 0
            && bracket_depth == 0
            && brace_depth == 0
            && (is_punct(*token, PunctuationKind::LeftBrace)
                || is_punct(*token, PunctuationKind::Semicolon)
                || is_header_clause_start(tokens, token_index))
        {
            return token_index;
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
    }
    tokens.len()
}

/// Expand a header clause deletion cleanly:
/// - If the clause is the sole content on its line (only horizontal whitespace
///   before and after, no comment), delete the entire line including its newline.
/// - Otherwise, delete the clause plus one adjacent horizontal space (preserving
///   any trailing comments and surrounding tokens cleanly).
fn expand_clause_deletion_span(source: &str, raw: Span) -> Span {
    let bytes = source.as_bytes();

    // Scan left to the start of the line.
    let mut line_start = raw.start;
    let mut only_whitespace_before = true;
    while line_start > 0 {
        let preceding_byte = bytes[line_start - 1];
        if preceding_byte == b'\n' {
            break;
        }
        if !matches!(preceding_byte, b' ' | b'\t' | b'\r') {
            only_whitespace_before = false;
            break;
        }
        line_start -= 1;
    }

    // Scan right to the end of the line.
    let mut line_end = raw.end;
    let mut only_whitespace_after = true;
    while line_end < bytes.len() {
        let current_byte = bytes[line_end];
        if current_byte == b'\n' {
            line_end += 1;
            break;
        }
        if !matches!(current_byte, b' ' | b'\t' | b'\r') {
            only_whitespace_after = false;
            break;
        }
        line_end += 1;
    }

    if only_whitespace_before && only_whitespace_after {
        return Span {
            start: line_start,
            end: line_end,
        };
    }

    // Inline clause on a shared line (e.g. `machine f() terminates? {` or
    // `machine f() terminates? // note`). Strip preceding horizontal spaces
    // if preceded by a token on the same line, else strip trailing spaces.
    let mut start = raw.start;
    let mut end = raw.end;
    if !only_whitespace_before {
        while start > 0 && matches!(bytes[start - 1], b' ' | b'\t') {
            start -= 1;
        }
    } else {
        while end < bytes.len() && matches!(bytes[end], b' ' | b'\t') {
            end += 1;
        }
    }
    Span { start, end }
}
