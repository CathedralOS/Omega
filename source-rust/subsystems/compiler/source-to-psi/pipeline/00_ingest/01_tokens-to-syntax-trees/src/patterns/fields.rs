// Duplicate-binding validation and entry wrapper for brace-delimited destructure field lists.

use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{MatchFieldAction, TableMatchField};
use syntax_trees::statement::TableOutcomeProofSelector;

/// Named and positional patterns introduce only the written bindings.
/// Waivers and value tests never reserve a name.
pub(crate) fn check_pattern_binding(
    input: Input<'_, '_>,
    earlier: &[TableMatchField],
    name: &str,
) -> Result<(), ParseError> {
    if earlier.iter().any(|field| {
        matches!(&field.action, MatchFieldAction::Bind(binding)
            if binding.as_str(&input) == name)
    }) {
        return Err(input.error_here(format!(
            "pattern binding `{name}` is introduced more than once in this pattern"
        )));
    }
    Ok(())
}

pub(crate) struct DestructureFields {
    pub(crate) fields: HandleSpan<TableMatchField>,
    pub(crate) has_rest: bool, // True when `..` appeared inside `{ ... }`.
    pub(crate) proof_selectors: HandleSpan<TableOutcomeProofSelector>, // Parsed after `;`, empty when no proof lane was written.
}

/// A destructure pattern's `{ fields; proof selectors }`. The field
/// values are expressions, so the expression frame machine parses it.
pub(crate) fn parse_destructure_fields<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, DestructureFields> {
    use crate::expressions::parse::{Goal, Parsed, run};
    match run(syntax_trees, input, Goal::DestructureFields)? {
        (Parsed::DestructureFields(fields), rest) => Ok((fields, rest)),
        (Parsed::Expression(_), _) => {
            unreachable!("a destructure-fields goal finishes with fields")
        }
    }
}
