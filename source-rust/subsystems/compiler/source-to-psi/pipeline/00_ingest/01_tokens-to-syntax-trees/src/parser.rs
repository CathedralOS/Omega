//! Parse token streams into unresolved syntax trees, preserving source order and spans.
//! `parse_into` and `parse_file` parse one file into a caller-owned syntax page;
//! `driver/parse_source_batch` owns multi-file page scheduling.
//! Grammar helpers and partial tree construction are private to this stage.

#![forbid(unsafe_code)]

pub use crate::token_input::cursor::CompactTokenInput;
pub use diagnostics::ParseRefusalKind;
pub use errors::parse_error::ParseError;

use crate::declarations::items::{ParsedDeclaration, parse_item};
use crate::token_input::cursor::Input;
use source_text::{SourceId, SourcePosition};
use std::sync::Arc;
use syntax_trees::{ParsedRootItems, ParsedSource, SyntaxTrees, item::Item};
use tokens::TokenStream;

// A nested grammar entry takes its own empty stack while the outer entry
// owns the active one. Completed entries leave storage for the next entry
// in this file; an error drops the unfinished frames with their local state.
#[derive(Default)]
pub(crate) struct FileContext<'tokens, 'source> {
    qualifiers: token_input::file_qualifiers::FileQualifiers<'tokens>,
    expression: std::cell::Cell<expressions::parse::Machine<'tokens, 'source>>,
    types: std::cell::Cell<Vec<types::references::TypeFrame<'tokens, 'source>>>,
    /// Whether the toolchain ships this file, when the caller knows. A
    /// file known to be authored may not declare even a compiler-known
    /// formula-less `proposition` (`propositions.rs`).
    pub(crate) toolchain: Option<bool>,
}

pub fn parse_into(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    tokens: &TokenStream<'_>,
) -> Result<ParsedRootItems, ParseError> {
    parse_file_items(syntax_trees, source_id, tokens, None)
}

/// Parse directly from a 5-byte/token SoA [`CompactTokenInput`] without
/// materializing a `Vec<Token>`.
pub fn parse_compact_into(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: Option<Arc<str>>,
    tokens: &CompactTokenInput<'_>,
) -> Result<ParsedRootItems, ParseError> {
    parse_compact_file_items(syntax_trees, source_id, shared_source, tokens, None)
}

/// Parse directly from a 5-byte/token SoA [`CompactTokenInput`] with an
/// explicit toolchain-origin flag for batch file compilation.
pub fn parse_compact_with_origin(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: Arc<str>,
    toolchain: Option<bool>,
    tokens: &CompactTokenInput<'_>,
) -> Result<ParsedRootItems, ParseError> {
    parse_compact_file_items(
        syntax_trees,
        source_id,
        Some(shared_source),
        tokens,
        toolchain,
    )
}

fn parse_file_items(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    tokens: &TokenStream<'_>,
    toolchain: Option<bool>,
) -> Result<ParsedRootItems, ParseError> {
    let file = FileContext {
        toolchain,
        ..FileContext::default()
    };
    let mut input = Input::new(source_id, tokens, syntax_trees);
    input.file = Some(&file);
    parse_input_items(syntax_trees, input, &file, tokens.source_text())
}

fn parse_compact_file_items(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: Option<Arc<str>>,
    tokens: &CompactTokenInput<'_>,
    toolchain: Option<bool>,
) -> Result<ParsedRootItems, ParseError> {
    let file = FileContext {
        toolchain,
        ..FileContext::default()
    };
    let mut input = Input::new_compact(source_id, tokens, shared_source, syntax_trees);
    input.file = Some(&file);
    parse_input_items(syntax_trees, input, &file, tokens.source_text())
}

fn parse_input_items<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    file: &'tokens FileContext<'tokens, 'source>,
    source_text: &str,
) -> Result<ParsedRootItems, ParseError> {
    let qualifiers = &file.qualifiers;
    let mut roots = ParsedRootItems::default();
    while !input.is_empty() {
        let (declaration, rest) = parse_item(syntax_trees, input)?;
        let region = input.source_span_until(rest).span;
        qualifiers.close_declaration(region, region, None);
        match declaration {
            ParsedDeclaration::Item(item) => {
                if matches!(item, Item::Use(_)) {
                    if roots.import_range.is_empty() {
                        roots.import_range.start = roots.items.len();
                    }
                    roots.import_range.end = roots.items.len() + 1;
                }
                roots.items.push(syntax_trees.push_root_item(item));
            }
            ParsedDeclaration::DataFamily(items) => {
                for item in items {
                    roots.items.push(syntax_trees.push_root_item(item));
                }
            }
            ParsedDeclaration::Mathematical(definition) => {
                syntax_trees.push_root_mathematical_definition(definition);
            }
        }
        input = rest;
    }

    crate::declarations::imports::reject_packed_contract_imports(syntax_trees, &roots)?;
    if let Some(site) = qualifiers.packed_instruction() {
        crate::declarations::imports::import_packed_contracts(syntax_trees, &mut roots, site);
    }
    crate::declarations::imports::check_file_aliases(syntax_trees, &roots, source_text)?;
    crate::declarations::imports::mark_product_operand_imports(syntax_trees, &roots, qualifiers);
    Ok(roots)
}

/// Transfer the streamed file's path and roots to its syntax record. The
/// caller can recycle its tokens as soon as this call returns.
pub fn parse_file(
    syntax_trees: &mut SyntaxTrees,
    lexed_source: &mut tokens::LexedSource,
) -> Result<ParsedSource, ParseError> {
    let path = std::mem::take(&mut lexed_source.path);
    // Every origin but the default, `User`, is a file the toolchain ships.
    let toolchain = lexed_source
        .origin
        .map(|origin| origin != Default::default());
    let root_items = parse_file_items(
        syntax_trees,
        lexed_source.source_id,
        &lexed_source.tokens,
        toolchain,
    )
    .map_err(|mut error| {
        let position = SourcePosition::of(
            lexed_source.tokens.source_text(),
            error.source_span.span.start,
        );
        error.location = Some((path.clone(), position));
        error
    })?;
    Ok(ParsedSource {
        source_id: lexed_source.source_id,
        path,
        source: lexed_source.tokens.shared_source(),
        origin: lexed_source.origin,
        root_items: root_items.items,
        import_root_range: root_items.import_range,
        scope: lexed_source.scope,
    })
}

mod statements {
    pub(crate) mod destructuring;
    pub(crate) mod expressions;
    pub(crate) mod local_data;
    pub(crate) mod parse;
    pub(crate) mod sequence;
}
mod transitions {
    pub(crate) mod blocks;
    pub(crate) mod targets;
}
mod contracts {
    pub(crate) mod clauses;
    pub(crate) mod conformance;
    pub(crate) mod effects;
    pub(crate) mod facts;
    pub(crate) mod signatures;
}
mod parameters {
    pub(crate) mod callable;
    #[cfg(test)]
    mod generic_parameters_tests;
    pub(crate) mod generics;
    pub(crate) mod relevance;
    pub(crate) mod requirements;
}
mod declarations {
    pub(crate) mod capabilities;
    pub(crate) mod conformances;
    pub(crate) mod constants;
    #[path = "data/data.rs"]
    pub(crate) mod data;
    pub(crate) mod domains;
    pub(crate) mod imports;
    pub(crate) mod items;
    pub(crate) mod machine_bodies;
    pub(crate) mod machines;
    pub(crate) mod mathematical_bindings;
    pub(crate) mod measures;
    pub(crate) mod namespaces;
    pub(crate) mod operators;
    pub(crate) mod propositions;
    pub(crate) mod traits;
}
mod expressions {
    pub(crate) mod context;
    pub(crate) mod membership;
    pub(crate) mod operators;
    pub(crate) mod parse;
    pub(crate) mod postfix;
    pub(crate) mod primary;
    pub(crate) mod proof_facts;
    pub(crate) mod static_arguments;
    #[cfg(test)]
    mod static_targets_tests;
}
mod assembly {
    pub(crate) mod parse;
}
mod errors {
    pub(crate) mod expected;
    pub(crate) mod parse_error;
}
mod token_input {
    pub(crate) mod compact;
    pub(crate) mod cursor;
    pub(crate) mod delimiters;
    pub(crate) mod file_qualifiers;
}
mod literals {
    pub(crate) mod numbers;
}
mod patterns {
    pub(crate) mod bindings;
    pub(crate) mod fields;
    pub(crate) mod positional;
    pub(crate) mod rows;
}
mod types {
    pub(crate) mod properties;
    #[cfg(test)]
    mod qualified_names;
    pub(crate) mod references;
    #[cfg(test)]
    mod remainder_tests;
    #[cfg(test)]
    mod static_argument_delimiters_tests;
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod test_support;
#[cfg(test)]
use test_support::{parse_syntax_trees, parse_syntax_trees_with_id};

#[cfg(test)]
use crate as parsing;
#[cfg(test)]
use source_files::LoadedSource;
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;
