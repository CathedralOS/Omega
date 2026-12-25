// Locates the unconditional insertion point in an authored `build` machine entry.

use crate::declarations::dependencies::edit::BUILD_MACHINE_NAME;
use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;
use tokens::{PunctuationKind, TokenKind, TokenStream};

#[derive(Debug)]
pub(super) struct BuildLayout {
    machine_indent: String,
    body_open_end: usize, // Byte offset right after `{` of the `build` machine body.
    body_close_start: usize, // Byte offset of the matching `}` of the `build` machine body.
    entry_end_start: usize, // Byte offset where the first transition/dispatch/nested state starts, or `body_close_start`.
}

impl BuildLayout {
    pub(super) fn insert_statement(&self, source: &str, statement: &str) -> Option<String> {
        let newline = if source.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        };
        let interior = &source[self.body_open_end..self.body_close_start];
        if interior.trim().is_empty() {
            let added = newline.len() * 2 + self.machine_indent.len() * 2 + 4 + statement.len();
            let mut replacement = String::with_capacity(source.len() - interior.len() + added);
            replacement.push_str(&source[..self.body_open_end]);
            replacement.push_str(newline);
            replacement.push_str(&self.machine_indent);
            replacement.push_str("    ");
            replacement.push_str(statement);
            replacement.push_str(newline);
            replacement.push_str(&self.machine_indent);
            replacement.push_str(&source[self.body_close_start..]);
            return Some(replacement);
        }
        let insertion_line_start = source[..self.entry_end_start]
            .rfind('\n')
            .map_or(0, |index| index + 1);
        let insertion_prefix = &source[insertion_line_start..self.entry_end_start];
        if !insertion_prefix.chars().all(char::is_whitespace) {
            return None;
        }
        let extra_indent = if self.entry_end_start == self.body_close_start {
            "    "
        } else {
            ""
        };
        let line_count = statement.bytes().filter(|&byte| byte == b'\n').count() + 1;
        let indent_len = insertion_prefix.len() + extra_indent.len();
        let mut replacement = String::with_capacity(
            source.len() + statement.len() + line_count * (indent_len + newline.len()),
        );
        replacement.push_str(&source[..insertion_line_start]);
        for (line_index, line) in statement.split('\n').enumerate() {
            if line_index > 0 {
                replacement.push_str(newline);
            }
            replacement.push_str(insertion_prefix);
            replacement.push_str(extra_indent);
            replacement.push_str(line);
        }
        replacement.push_str(newline);
        replacement.push_str(&source[insertion_line_start..]);
        Some(replacement)
    }
}

// Outer `None` means no `build` machine exists; inner `None` means the machine header or
// braces are noncanonical, letting the planner distinguish body-layout from signature fallbacks.
pub(super) fn discover_build_layout(
    parsed: &source_syntax::ParsedText<'_>,
    receiver: &str,
) -> Option<Option<BuildLayout>> {
    let source_syntax::ParsedText { tokens, syntax } = parsed;
    let source = tokens.source_text();
    let build = syntax.root_items().find_map(|item| {
        if let Item::Machine(machine) = item
            && machine.name.as_str(syntax) == BUILD_MACHINE_NAME
        {
            Some(machine)
        } else {
            None
        }
    })?;
    let semantic = semantic_indices(tokens);
    let name_span = build.name.source_span().span;
    let Some(name_position) = semantic.iter().position(|&index| {
        tokens.span(index) == name_span && tokens.spelling(index) == BUILD_MACHINE_NAME
    }) else {
        return Some(None);
    };
    let expected_before = name_position
        .checked_sub(1)
        .and_then(|position| semantic.get(position))
        .is_some_and(|&index| tokens.spelling(index) == "machine");
    let expected_after = ["(", receiver, ":", "@", "mutable", "BuildPlan", ")", "{"];
    if !expected_before
        || expected_after.iter().enumerate().any(|(offset, expected)| {
            semantic
                .get(name_position + 1 + offset)
                .is_none_or(|&index| tokens.spelling(index) != *expected)
        })
    {
        return Some(None);
    }
    let machine_token = semantic[name_position - 1];
    let body_open = semantic[name_position + expected_after.len()];
    let Some(body_close) = matching_brace(tokens, body_open) else {
        return Some(None);
    };
    let machine_indent = line_indent(source, tokens.span(machine_token).start)
        .unwrap_or_default()
        .to_owned();
    let states = syntax.items.state_handles(build.states);
    let Some(entry) = states.first().map(|handle| syntax.items.state(*handle)) else {
        return Some(None);
    };
    let entry_boundary = syntax
        .items
        .statements(entry.statements)
        .iter()
        .find_map(|handle| {
            if let StatementNode::Dispatch(handle) = syntax.statements.statement(*handle) {
                Some(syntax.statements.dispatch(*handle).source_span.span.start)
            } else if let StatementNode::Transition(transition_handle) =
                syntax.statements.statement(*handle)
            {
                Some(
                    syntax
                        .statements
                        .transition(*transition_handle)
                        .source_span
                        .span
                        .start,
                )
            } else {
                None
            }
        })
        .or_else(|| {
            states.get(1).map(|handle| {
                let state = syntax.items.state(*handle);
                state.name.source_span().span.start
            })
        });
    let entry_end_start = if let Some(bound) = entry_boundary {
        let Some(start) = entry_insertion_start(tokens, body_open, body_close, bound) else {
            return Some(None);
        };
        start
    } else {
        tokens.span(body_close).start
    };
    Some(Some(BuildLayout {
        machine_indent,
        body_open_end: tokens.span(body_open).end,
        body_close_start: tokens.span(body_close).start,
        entry_end_start,
    }))
}

// Dependency rows belong in the implicit entry before its first dispatch, transition, or
// nested state. We track delimiter depth so semicolons inside nested blocks do not reset the
// statement boundary, returning the start of the statement that reaches `bound`.
fn entry_insertion_start(
    tokens: &TokenStream<'_>,
    body_open: usize,
    body_close: usize,
    bound: usize,
) -> Option<usize> {
    let mut depth = 0usize;
    let mut start = None;
    for token in tokens
        .iter_range(body_open + 1..body_close)
        .filter(|token| !token.is_trivia())
    {
        start.get_or_insert(token.span.start);
        if token.span.start >= bound {
            return start;
        }
        if let TokenKind::Punctuation(
            PunctuationKind::LeftBrace | PunctuationKind::LeftParen | PunctuationKind::LeftBracket,
        ) = token.kind
        {
            depth = depth.checked_add(1)?;
        } else if let TokenKind::Punctuation(
            PunctuationKind::RightBrace
            | PunctuationKind::RightParen
            | PunctuationKind::RightBracket,
        ) = token.kind
        {
            depth = depth.checked_sub(1)?;
        } else if matches!(
            token.kind,
            TokenKind::Punctuation(PunctuationKind::Semicolon)
        ) && depth == 0
        {
            start = None;
        }
    }
    None
}

fn semantic_indices(tokens: &TokenStream<'_>) -> Vec<usize> {
    (0..tokens.len())
        .filter(|&index| !tokens.is_trivia(index))
        .collect()
}

fn matching_brace(tokens: &TokenStream<'_>, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate().skip(open) {
        match token.punctuation() {
            Some(PunctuationKind::LeftBrace) => depth = depth.checked_add(1)?,
            Some(PunctuationKind::RightBrace) => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(index);
                }
            }
            _ => {}
        }
    }
    None
}

fn line_indent(source: &str, offset: usize) -> Option<&str> {
    let line_start = source[..offset].rfind('\n').map_or(0, |index| index + 1);
    let prefix = &source[line_start..offset];
    prefix.chars().all(char::is_whitespace).then_some(prefix)
}

#[cfg(test)]
mod tests {
    use super::discover_build_layout;

    #[test]
    fn quoted_delimiters_leave_the_build_body_and_dependency_row_intact() {
        let source = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "}" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "(" }));
}
"#;
        let layout = discover_build_layout(&source_syntax::parse_text(source).unwrap(), "builder")
            .unwrap()
            .unwrap();
        assert_eq!(layout.body_close_start, source.rfind('}').unwrap());
        let inserted = layout.insert_statement(source, "other();").unwrap();
        assert_eq!(inserted, source.replace("\n}\n", "\n    other();\n}\n"));
    }
}
