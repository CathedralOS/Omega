// Lightweight in-memory parse helper for source-editing tools: `parse_text` lexes a `&str`
// into a `TokenStream` and parses it into `SyntaxTrees`, returning both together in
// `ParsedText` so callers can query `use` imports (`imports`) and top-level unconditional
// entry-state call spans (`entry_call_spans`) while keeping the original tokens for edits.

// Scope boundary: single-file, in-memory parsing only — performs no package resolution,
// import loading, or semantic checking; multi-file compilation lives in `source-to-psi`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub use source_text::Span;
pub use tokens;

use source_text::SourceId;
use syntax_trees::SyntaxTrees;
use tokens::{TokenScratch, TokenStream};

pub struct ParsedText<'text> {
    pub tokens: TokenStream<'text>, // Contiguous lexical partition of the input `&str`.
    pub syntax: SyntaxTrees,        // Parsed syntax forest backed by the same source text.
}

/// A file import from a parsed module, with its package qualifier kept
/// separate from the path resolved relative to that package.
pub struct FileImport<'source> {
    pub span: Span,
    pub package: Option<&'source str>, // Leading package qualifier when written; `None` for local file imports.
    pub alias: &'source str,
    pub path: std::sync::Arc<str>, // Relative `.omg` path joined with `/` from the import components.
}

impl ParsedText<'_> {
    /// Spans of unconditional calls in the entry state. A nested
    /// expression or call in another machine cannot establish a direct row.
    pub fn entry_call_spans(&self, machine_name: &str) -> Vec<Span> {
        use syntax_trees::{expression::ExpressionNode, item::Item, statement::StatementNode};
        let syntax = &self.syntax;
        let mut targets = Vec::new();
        for item in syntax.root_items() {
            let Item::Machine(machine) = item else {
                continue;
            };
            if machine.attached_data.is_some() || machine.name.as_str(syntax) != machine_name {
                continue;
            }
            let Some(&entry) = syntax.items.state_handles(machine.states).first() else {
                continue;
            };
            for &handle in syntax
                .items
                .statements(syntax.items.state(entry).statements)
            {
                let expression = match syntax.statements.statement(handle) {
                    StatementNode::Call(statement) => statement.expression,
                    StatementNode::LocalData(local_handle)
                        if syntax
                            .statements
                            .local_data(*local_handle)
                            .initial_value
                            .is_valid() =>
                    {
                        syntax.statements.local_data(*local_handle).initial_value
                    }
                    StatementNode::Assembly(_)
                    | StatementNode::RootBinding(_)
                    | StatementNode::AssemblyFact(_)
                    | StatementNode::Assignment(_)
                    | StatementNode::ProofOutputBindingStatement(_)
                    | StatementNode::Expression(_)
                    | StatementNode::LocalData(_)
                    | StatementNode::Transition(_)
                    | StatementNode::Dispatch(_)
                    | StatementNode::AuthoredAssembly(_) => continue,
                };
                if let ExpressionNode::Call(_) = syntax.expressions.expression(expression) {
                    targets.push(syntax.expressions.source_span(expression).span);
                }
            }
        }
        targets
    }

    pub fn imports(&self) -> impl Iterator<Item = FileImport<'_>> {
        let syntax = &self.syntax;
        syntax.root_items().filter_map(move |item| {
            let syntax_trees::item::Item::Use(import) = item else {
                return None;
            };
            let mut path = String::new();
            for component in syntax.items.identifier_path_members(import.components) {
                if !path.is_empty() {
                    path.push('/');
                }
                path.push_str(component.as_str(syntax));
            }
            path.push_str(".omg");
            Some(FileImport {
                span: import.span.span,
                alias: import.alias.as_str(syntax),
                package: import.root.as_ref().map(|root| root.as_str(syntax)),
                path: std::sync::Arc::from(path),
            })
        })
    }
}

#[derive(Debug)]
pub enum SourceParseError {
    Lex {
        message: std::sync::Arc<str>,
        span: Span,
    },
    Parse {
        message: std::sync::Arc<str>,
        span: Span,
    },
}

pub fn parse_text(text: &str) -> Result<ParsedText<'_>, SourceParseError> {
    let tokens =
        source_lexer::lex_unit_reusing(text, &mut TokenScratch::default()).map_err(|error| {
            SourceParseError::Lex {
                message: error.message,
                span: error.span,
            }
        })?;
    let source = SourceId::default();
    let mut syntax = SyntaxTrees::new(source);
    syntax.reserve_for_source_bytes(text.len());
    source_parser::parse_into(&mut syntax, source, &tokens).map_err(|error| {
        SourceParseError::Parse {
            message: error.message,
            span: error.source_span.span,
        }
    })?;
    Ok(ParsedText { tokens, syntax })
}

fn is_logical_filename_component(segment: &str) -> bool {
    !segment.is_empty()
        && segment
            .chars()
            .all(|character| character.is_alphanumeric() || matches!(character, '_' | '-'))
}

fn next_non_trivia(tokens: &TokenStream<'_>, mut index: usize) -> Option<usize> {
    let kinds = tokens.kinds_raw();
    while index < kinds.len() {
        if !tokens::CompactTokenKind(kinds[index]).is_trivia() {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// Root-level `use` import discovered directly from the SIMD token stream.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScannedUseImport {
    pub package: Option<std::sync::Arc<str>>,
    pub path: std::sync::Arc<str>,
}

fn scan_use_imports_inner(
    text: &str,
    scratch: &mut TokenScratch,
    include_rooted: bool,
    mut on_import: impl FnMut(Option<&str>, String),
) -> bool {
    use tokens::{CompactTokenKind, KeywordKind, PunctuationKind, TokenKind};
    let Ok(tokens) = source_lexer::lex_unit_reusing(text, scratch) else {
        return false;
    };
    let left_brace_tag =
        CompactTokenKind::from_token_kind(TokenKind::Punctuation(PunctuationKind::LeftBrace)).0;
    let right_brace_tag =
        CompactTokenKind::from_token_kind(TokenKind::Punctuation(PunctuationKind::RightBrace)).0;
    let use_tag = CompactTokenKind::from_token_kind(TokenKind::Keyword(KeywordKind::Use)).0;
    let kinds = tokens.kinds_raw();
    let starts = tokens.starts();
    let mut brace_depth = 0usize;
    let mut token_index = 0usize;
    while token_index < kinds.len() {
        let kind_byte = kinds[token_index];
        if kind_byte == left_brace_tag {
            brace_depth += 1;
            token_index += 1;
            continue;
        }
        if kind_byte == right_brace_tag {
            brace_depth = brace_depth.saturating_sub(1);
            token_index += 1;
            continue;
        }
        if brace_depth == 0 && kind_byte == use_tag {
            let Some(mut cursor) = next_non_trivia(&tokens, token_index + 1) else {
                break;
            };
            let mut package_qualifier: Option<&str> = None;
            if kinds[cursor] == left_brace_tag {
                if !include_rooted {
                    // Package-qualified `use {package}/...;` import; skip without changing depth.
                    token_index = cursor;
                    continue;
                }
                let Some(package_index) = next_non_trivia(&tokens, cursor + 1) else {
                    token_index = cursor + 1;
                    continue;
                };
                if tokens.kind(package_index) != TokenKind::Identifier {
                    token_index = cursor;
                    continue;
                }
                let Some(close_brace) = next_non_trivia(&tokens, package_index + 1) else {
                    token_index = package_index + 1;
                    continue;
                };
                if kinds[close_brace] != right_brace_tag {
                    token_index = cursor;
                    continue;
                }
                let Some(slash_index) = next_non_trivia(&tokens, close_brace + 1) else {
                    token_index = close_brace + 1;
                    continue;
                };
                if tokens.kind(slash_index) != TokenKind::Punctuation(PunctuationKind::Slash) {
                    token_index = slash_index;
                    continue;
                }
                let Some(first_component) = next_non_trivia(&tokens, slash_index + 1) else {
                    token_index = slash_index + 1;
                    continue;
                };
                package_qualifier = Some(tokens.spelling(package_index));
                cursor = first_component;
            }
            let mut import_path = String::new();
            let mut valid_import = false;
            loop {
                let component_start_byte = starts[cursor] as usize;
                let mut component_end_byte = component_start_byte;
                let mut component_cursor = cursor;
                let mut component_tokens = 0usize;
                while component_cursor < kinds.len() {
                    let next_start = starts[component_cursor] as usize;
                    if component_tokens > 0 && next_start != component_end_byte {
                        break;
                    }
                    let spelling = tokens.spelling(component_cursor);
                    if !is_logical_filename_component(spelling) {
                        break;
                    }
                    component_end_byte = starts[component_cursor + 1] as usize;
                    component_cursor += 1;
                    component_tokens += 1;
                }
                if component_tokens == 0 {
                    break;
                }
                if !import_path.is_empty() {
                    import_path.push('/');
                }
                import_path.push_str(&text[component_start_byte..component_end_byte]);
                let Some(delimiter) = next_non_trivia(&tokens, component_cursor) else {
                    cursor = component_cursor;
                    break;
                };
                match tokens.kind(delimiter) {
                    TokenKind::Punctuation(PunctuationKind::Slash) => {
                        let Some(next_component) = next_non_trivia(&tokens, delimiter + 1) else {
                            cursor = delimiter + 1;
                            break;
                        };
                        cursor = next_component;
                    }
                    TokenKind::Punctuation(PunctuationKind::Dot) => {
                        let Some(ext_index) = next_non_trivia(&tokens, delimiter + 1) else {
                            cursor = delimiter + 1;
                            break;
                        };
                        if tokens.spelling(ext_index) != "omg" {
                            cursor = ext_index;
                            break;
                        }
                        let Some(after_ext) = next_non_trivia(&tokens, ext_index + 1) else {
                            cursor = ext_index + 1;
                            break;
                        };
                        let terminator = if tokens.spelling(after_ext) == "as" {
                            let Some(alias_index) = next_non_trivia(&tokens, after_ext + 1) else {
                                cursor = after_ext + 1;
                                break;
                            };
                            if tokens.kind(alias_index) != TokenKind::Identifier {
                                cursor = alias_index;
                                break;
                            }
                            let Some(semi_index) = next_non_trivia(&tokens, alias_index + 1) else {
                                cursor = alias_index + 1;
                                break;
                            };
                            semi_index
                        } else {
                            after_ext
                        };
                        if tokens.kind(terminator)
                            == TokenKind::Punctuation(PunctuationKind::Semicolon)
                        {
                            import_path.push_str(".omg");
                            valid_import = true;
                            cursor = terminator + 1;
                        } else {
                            cursor = terminator;
                        }
                        break;
                    }
                    TokenKind::Identifier
                    | TokenKind::NumericLiteral(_)
                    | TokenKind::StringLiteral
                    | TokenKind::Keyword(_)
                    | TokenKind::Punctuation(_)
                    | TokenKind::Whitespace
                    | TokenKind::Comment(_) => {
                        cursor = delimiter;
                        break;
                    }
                }
            }
            if valid_import {
                on_import(package_qualifier, import_path);
            }
            token_index = cursor;
            continue;
        }
        token_index += 1;
    }
    tokens.recycle(scratch);
    true
}

/// Scans root-level local `use <path>.omg;` imports directly from the SIMD token stream
/// without building a full syntax tree, reusing `scratch` across files.
///
/// Matches the exact grammar of `UseItem { root: None, .. }`: at brace depth 0, a `use`
/// keyword not followed by `{` introduces slash-separated contiguous logical filename
/// components terminated by `.omg` (plus optional `as <identifier>`) and `;`.
pub fn scan_local_use_imports_reusing(
    text: &str,
    scratch: &mut TokenScratch,
    imports: &mut Vec<String>,
) -> bool {
    imports.clear();
    scan_use_imports_inner(text, scratch, false, |_, path| imports.push(path))
}

/// Scans all root-level `use` imports (both local `use <path>.omg;` and
/// package-qualified `use {<package>}/<path>.omg;`) directly from the SIMD token
/// stream without building a syntax tree, reusing `scratch` across files.
pub fn scan_use_imports_reusing(
    text: &str,
    scratch: &mut TokenScratch,
    imports: &mut Vec<ScannedUseImport>,
) -> bool {
    imports.clear();
    scan_use_imports_inner(text, scratch, true, |package, path| {
        imports.push(ScannedUseImport {
            package: package.map(std::sync::Arc::from),
            path: std::sync::Arc::from(path),
        });
    })
}

#[cfg(test)]
mod tests {
    use super::{parse_text, scan_local_use_imports_reusing};
    use tokens::TokenScratch;

    #[test]
    fn scan_local_use_imports_matches_parse_text_across_forms() {
        let source = r#"
// use commented_out.omg;
/* outer /* use nested_comment.omg; */ use still_comment.omg; */
use alpha_main.omg as alpha_app;
use main.omg;
use sub/dir/my-module.omg as mod_alias;
use {omega}/build/dependency.omg;
use {system}/time/time_host.omg as time_host;

machine sample() {
    let text: @[u8] = "use inside_string.omg;";
    let value: u64 = 1;
}

use trailing/local_helper.omg as helper;
"#;
        let parsed = parse_text(source).expect("sample source parses cleanly");
        let expected: Vec<String> = parsed
            .imports()
            .filter(|import| import.package.is_none())
            .map(|import| import.path.as_ref().to_owned())
            .collect();

        let mut scratch = TokenScratch::default();
        let mut scanned = Vec::new();
        assert!(scan_local_use_imports_reusing(
            source,
            &mut scratch,
            &mut scanned
        ));
        assert_eq!(scanned, expected);
        assert_eq!(
            scanned,
            vec![
                "alpha_main.omg",
                "main.omg",
                "sub/dir/my-module.omg",
                "trailing/local_helper.omg",
            ]
        );

        let expected_all: Vec<super::ScannedUseImport> = parsed
            .imports()
            .map(|import| super::ScannedUseImport {
                package: import.package.map(std::sync::Arc::from),
                path: import.path,
            })
            .collect();
        let mut scanned_all = Vec::new();
        assert!(super::scan_use_imports_reusing(
            source,
            &mut scratch,
            &mut scanned_all
        ));
        assert_eq!(scanned_all, expected_all);
    }

    #[test]
    fn parse_text_rejects_chained_float_regardless_of_trailing_padding() {
        let base = "machine f() { x = 1.5.2.3.4; }";
        for total_len in [base.len(), 63, 64, 65, base.len() + 60, 128] {
            let padded = format!("{base}{}", " ".repeat(total_len.saturating_sub(base.len())));
            assert!(
                parse_text(&padded).is_err(),
                "expected chained float parse error at length {total_len}"
            );
        }

        for valid in [
            "machine f() { x = 1.5; }",
            "machine f() { x = 1.5e-2; }",
            "machine f() { x = a[1..2]; }",
            "machine f() { x = a[1..=2]; }",
            "machine f() { x = 1.abs(); }",
            "machine f() { x = 1.5.abs(); }",
        ] {
            for total_len in [valid.len(), 63, 64, 65, valid.len() + 60] {
                let padded = format!(
                    "{valid}{}",
                    " ".repeat(total_len.saturating_sub(valid.len()))
                );
                assert!(
                    parse_text(&padded).is_ok(),
                    "expected valid program `{valid}` to parse at length {total_len}"
                );
            }
        }
    }
}
