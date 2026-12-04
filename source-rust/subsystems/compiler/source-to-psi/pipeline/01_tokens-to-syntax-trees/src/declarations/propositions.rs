use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::parameters::callable::parse_optional_parameters;
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{PropositionBody, PropositionDefinition};
use tokens::PunctuationKind;

pub(crate) fn parse_proposition_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, PropositionDefinition> {
    let (name, input) = input.take_identifier()?;
    let (generic_parameters, input) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::PropositionDeclaration,
    )?;
    if !generic_parameters.lifetime_parameters.is_empty() {
        return Err(input.error_here(
            "proposition binders are proof-static and cannot declare lifetime parameters",
        ));
    }
    let (parameters, input) = parse_optional_parameters(syntax_trees, input)?;

    // mathematical_bindings.md#scope: formula-less and `evidence`-carrying
    // propositions are retired. Name a predicate with a parameterized `let`
    // and carry a witness in ordinary constrained data. Only the core
    // library's compiler-known assembly effects stay formula-less, and an
    // authored file may not declare even those names.
    let compiler_known = input.file.is_none_or(|file| file.toolchain != Some(false))
        && language_core::core_vocabulary::CoreVocabularyCatalog::classify_bundled(
            language_core::bundled_files::BundledFile::CoreAssemblyModel,
            name.as_str(syntax_trees),
        )
        .is_some();
    let (body, transparent_formula_source_span, input) = if input
        .at_punctuation(PunctuationKind::Semicolon)
    {
        if !compiler_known {
            return Err(input.error_here(
                "a formula-less `proposition` is retired; name the predicate with `let name(...): |proof|::Strict<0> = formula;`",
            ));
        }
        (
            PropositionBody::Primitive,
            None,
            input.take_punctuation(PunctuationKind::Semicolon, ";")?,
        )
    } else if input.at_contextual("evidence") {
        return Err(input.error_here(
            "`proposition ... evidence ...` is retired; carry the witness in ordinary constrained data or a theorem parameter",
        ));
    } else if input.at_punctuation(PunctuationKind::LeftBrace) {
        return Err(input.error_here(
            "`{ Evidence; }` proposition evidence is retired; write `evidence Evidence;` after the proposition signature",
        ));
    } else if input.at_punctuation(PunctuationKind::Equal) {
        let input = input.take_punctuation(PunctuationKind::Equal, "=")?;
        let formula_start = input;
        let (proposition, formula_end) =
            parse_expression_handle_without_struct_literals(syntax_trees, input)?;
        let formula_source_span = formula_start.source_span_until(formula_end);
        let input = formula_end.take_punctuation(PunctuationKind::Semicolon, ";")?;
        (
            PropositionBody::Transparent { proposition },
            Some(formula_source_span),
            input,
        )
    } else {
        return Err(input.expected_one_of_here(&["`= fact;` for a transparent proposition"]));
    };

    Ok((
        PropositionDefinition {
            name,
            is_public: false,
            type_parameters: generic_parameters.type_parameters,
            parameters,
            transparent_formula_source_span,
            body,
        },
        input,
    ))
}
