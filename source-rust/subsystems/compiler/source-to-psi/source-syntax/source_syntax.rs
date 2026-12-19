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
    pub path: String, // Relative `.omg` path joined with `/` from the import components.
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
                    StatementNode::LocalData(local) if local.initial_value.is_valid() => {
                        local.initial_value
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
                path,
            })
        })
    }
}

#[derive(Debug)]
pub enum SourceParseError {
    Lex { message: String, span: Span },
    Parse { message: String, span: Span },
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
