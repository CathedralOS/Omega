//! Parse 5-byte/token SoA token streams into unresolved syntax trees, preserving source
//! order and spans. `parse_into` and `parse_with_shared_source` parse one stream into a caller-owned
//! syntax page; `driver/parse_source_batch` owns multi-file page scheduling.
//! Grammar helpers and partial tree construction are private to this stage.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We turn 5-byte/token SoA `TokenStream`s into unresolved `SyntaxTrees` while
// preserving source order and byte spans. Callers enter through whole-stream
// parsing (`parse_into`, `parse_with_shared_source`, or `parse_structural_tokens`),
// pre-sizing the target `SyntaxTrees` from `source.len()`, funneling declarations
// through `parse_chunk_items`, and running file-level import finalization
// (`reject_packed_contract_imports`, `import_packed_contracts`,
// `check_file_aliases`, and `mark_product_operand_imports`).
//
// Expression and type stacks are local to the parser thread. Reentrant
// grammar entries borrow a spare stack until the outer rule resumes.

// This stage stops at unresolved syntax trees and file-local import/alias
// checks. Multi-file page scheduling belongs to `driver/parse_source_batch`,
// and name resolution, typing, and semantic validation belong to later stages.

pub use diagnostics::ParseRefusalKind;
pub use errors::parse_error::ParseError;

use crate::declarations::items::{ParsedDeclaration, parse_item};
use crate::token_input::cursor::Input;
use source_text::SourceId;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::{Item, Machine};
use syntax_trees::{ParsedRootItems, SyntaxTrees};
use tokens::{TokenStream, TokenStructure};

// Each file reuses parser storage. A nested grammar entry takes an empty
// stack while its caller holds the active one, except for pending machines
// where each nested body owns a suffix of the same stack.
pub(crate) struct FileContext<'tokens> {
    qualifiers: token_input::file_qualifiers::FileQualifiers<'tokens>, // Tracks file-qualified paths, packed instructions, and build/root operands for import finalization.
    transition_subjects: std::cell::Cell<Vec<ExpressionHandle>>, // Scratch buffer for multi-subject transition headers.
    pending_machines: std::cell::RefCell<Vec<Machine>>, // Shared across nested machine bodies by suffix; callers must drain only their own slice.
}

/// Parses one 5-byte/token SoA [`TokenStream`] into `syntax_trees`.
pub fn parse_into(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    tokens: &TokenStream<'_>,
) -> Result<ParsedRootItems, ParseError> {
    parse_with_shared_source(syntax_trees, source_id, tokens.shared_source(), tokens)
}

/// Parses one 5-byte/token SoA [`TokenStream`] with an explicit shared source handle for batch file compilation.
pub fn parse_with_shared_source(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: tokens::SlabStr,
    tokens: &TokenStream<'_>,
) -> Result<ParsedRootItems, ParseError> {
    with_lossless_structure(tokens, |structure| {
        parse_structural_tokens(syntax_trees, source_id, shared_source, tokens, structure)
    })
}

thread_local! {
    static LOSSLESS_STRUCTURE: std::cell::Cell<TokenStructure> =
        std::cell::Cell::new(TokenStructure::default());
}

fn with_lossless_structure<Output>(
    tokens: &TokenStream<'_>,
    parse: impl FnOnce(&TokenStructure) -> Output,
) -> Output {
    let mut structure = LOSSLESS_STRUCTURE.take();
    structure.index_lossless(tokens);
    let result = parse(&structure);
    LOSSLESS_STRUCTURE.set(structure);
    result
}

// Keep the primary parser in place. Only a grammar crossing that re-enters
// an active parser needs a spare, which is returned even on syntax errors.
fn with_parser<Parser: Default + 'static, Output>(
    primary: &'static std::thread::LocalKey<std::cell::RefCell<Parser>>,
    spares: &'static std::thread::LocalKey<std::cell::RefCell<Vec<Parser>>>,
    parse: impl FnOnce(&mut Parser) -> Output,
) -> Output {
    #[cold]
    #[inline(never)]
    fn nested<Parser: Default + 'static, Output>(
        spares: &'static std::thread::LocalKey<std::cell::RefCell<Vec<Parser>>>,
        parse: impl FnOnce(&mut Parser) -> Output,
    ) -> Output {
        let mut parser = spares.with_borrow_mut(Vec::pop).unwrap_or_default();
        let result = parse(&mut parser);
        spares.with_borrow_mut(|pool| pool.push(parser));
        result
    }
    primary.with(|slot| match slot.try_borrow_mut() {
        Ok(mut parser) => parse(&mut parser),
        Err(_) => nested(spares, parse),
    })
}

#[derive(Default)]
struct ParserScratch {
    subjects: Vec<ExpressionHandle>,
    machines: Vec<Machine>,
    qualifiers: token_input::file_qualifiers::QualifierScratch,
}

thread_local! {
    static THREAD_PARSER_SCRATCH: std::cell::Cell<ParserScratch> =
        std::cell::Cell::new(ParserScratch::default());
}

fn take_thread_scratch() -> ParserScratch {
    THREAD_PARSER_SCRATCH.with(std::cell::Cell::take)
}

fn return_thread_scratch(scratch: ParserScratch) {
    THREAD_PARSER_SCRATCH.set(scratch);
}

impl<'tokens> FileContext<'tokens> {
    fn from_scratch(source: &'tokens str, scratch: ParserScratch) -> Self {
        Self {
            qualifiers: token_input::file_qualifiers::FileQualifiers::new(
                source,
                scratch.qualifiers,
            ),
            transition_subjects: std::cell::Cell::new(scratch.subjects),
            pending_machines: std::cell::RefCell::new(scratch.machines),
        }
    }

    fn take_scratch(&self) -> ParserScratch {
        let mut subjects = self.transition_subjects.take();
        let mut machines = self.pending_machines.take();
        subjects.clear();
        machines.clear();
        ParserScratch {
            subjects,
            machines,
            qualifiers: self.qualifiers.recycle(),
        }
    }
}

/// Parse one lexer stream using its exact byte and structural masks.
pub fn parse_structural_tokens(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: tokens::SlabStr,
    tokens: &TokenStream<'_>,
    structure: &TokenStructure,
) -> Result<ParsedRootItems, ParseError> {
    syntax_trees.reserve_for_source_bytes(tokens.source_text().len());
    let file = FileContext::from_scratch(tokens.source_text(), take_thread_scratch());
    let result = {
        let mut input =
            Input::with_shared_source(source_id, tokens, shared_source, structure, syntax_trees);
        input.file = Some(&file);
        parse_input_items(syntax_trees, input, &file, tokens.source_text())
    };
    return_thread_scratch(file.take_scratch());
    result
}

/// Parse top-level declarations of an already syntax-checked stream while
/// skipping `{ ... }` machine and trait-default bodies.
pub fn parse_structural_tokens_declarations_only(
    syntax_trees: &mut SyntaxTrees,
    source_id: SourceId,
    shared_source: tokens::SlabStr,
    tokens: &TokenStream<'_>,
    structure: &TokenStructure,
) -> Result<ParsedRootItems, ParseError> {
    syntax_trees.reserve_for_source_bytes(tokens.source_text().len() / 8);
    let file = FileContext::from_scratch(tokens.source_text(), take_thread_scratch());
    let result = {
        let input =
            Input::with_shared_source(source_id, tokens, shared_source, structure, syntax_trees)
                .with_skip_bodies(true);
        let mut roots = ParsedRootItems::for_source_bytes(tokens.source_text().len() / 8);
        parse_chunk_items(syntax_trees, input, &file, &mut roots)?;
        Ok(roots)
    };
    return_thread_scratch(file.take_scratch());
    result
}

fn parse_chunk_items<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    file: &'tokens FileContext<'tokens>,
    roots: &mut ParsedRootItems,
) -> Result<(), ParseError> {
    let qualifiers = &file.qualifiers;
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
    Ok(())
}

fn finalize_file_imports(
    syntax_trees: &mut SyntaxTrees,
    roots: &mut ParsedRootItems,
    file: &FileContext<'_>,
    source_text: &str,
) -> Result<(), ParseError> {
    let qualifiers = &file.qualifiers;
    crate::declarations::imports::reject_packed_contract_imports(syntax_trees, roots)?;
    if let Some(site) = qualifiers.packed_instruction() {
        crate::declarations::imports::import_packed_contracts(syntax_trees, roots, site);
    }
    crate::declarations::imports::check_file_aliases(syntax_trees, roots, source_text)?;
    crate::declarations::imports::mark_product_operand_imports(syntax_trees, roots, qualifiers);
    Ok(())
}

fn parse_input_items<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    file: &'tokens FileContext<'tokens>,
    source_text: &str,
) -> Result<ParsedRootItems, ParseError> {
    let mut roots = ParsedRootItems::for_source_bytes(source_text.len());
    parse_chunk_items(syntax_trees, input, file, &mut roots)?;
    finalize_file_imports(syntax_trees, &mut roots, file, source_text)?;
    Ok(roots)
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
mod declarations;
mod expressions {
    pub(crate) mod context;
    pub(crate) mod membership;
    pub(crate) mod operators;
    #[path = "parse/parse.rs"]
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

/// Release thread-local parser, token-structure, expression, and type-parser scratch on this thread.
pub fn purge_thread_local_scratch() {
    let _ = LOSSLESS_STRUCTURE.try_with(std::cell::Cell::take);
    let _ = THREAD_PARSER_SCRATCH.try_with(std::cell::Cell::take);
    expressions::parse::purge_thread_local_scratch();
    types::references::purge_thread_local_scratch();
    declarations::bindings::imports::purge_thread_local_scratch();
    patterns::bindings::purge_thread_local_scratch();
    token_input::file_qualifiers::purge_thread_local_scratch();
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
use source_lexer as lexing;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;
