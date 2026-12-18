// Parses `measure` declarations (both `lexicographic` tuple measures and
// single-parameter computed measures).

use crate::expressions::parse::{ListKind, parse_expression_list};
use crate::parameters::callable::{parse_optional_parameters, parse_optional_return_type};
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::MeasureDefinition;

pub(crate) fn parse_measure_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, MeasureDefinition> {
    let body_start_tokens = input.len();
    let (name, input) = parse_path_handle_span(input, |member| {
        syntax_trees.items.append_identifier_path_member(member)
    })?;

    let mut measure = MeasureDefinition {
        name,
        ..MeasureDefinition::default()
    };
    let (kind, input) = if input.at_contextual("lexicographic") {
        measure.lexicographic = true;
        (
            ListKind::Lexicographic,
            input.take_contextual("lexicographic")?,
        )
    } else {
        let (parameters, input) = parse_optional_parameters(syntax_trees, input)?;
        // Resolution diagnoses invalid arity or a missing result.
        if let [parameter] = syntax_trees.items.state_parameters(parameters) {
            measure.parameter = *parameter;
        }
        let (return_type, input) = parse_optional_return_type(syntax_trees, input)?;
        measure.return_type = return_type;
        (ListKind::Computed, input)
    };
    let (body, input) = parse_expression_list(syntax_trees, input, kind)?;
    measure.body = body;
    measure.token_count = body_start_tokens.saturating_sub(input.len());
    Ok((measure, input))
}
