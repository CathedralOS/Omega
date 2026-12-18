// Parses `proposition` declarations, admitting only compiler-known assembly
// model vocabulary and rejecting retired authored propositions.

use crate::parameters::callable::parse_optional_parameters;
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::PropositionDefinition;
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
    if input.at_contextual("evidence") || input.at_punctuation(PunctuationKind::LeftBrace) {
        return Err(input.error_here(
            "`proposition` evidence is retired; carry the witness in ordinary constrained data or a theorem parameter",
        ));
    }
    let compiler_known = input.at_punctuation(PunctuationKind::Semicolon)
        && input.file.is_none_or(|file| file.toolchain != Some(false))
        && language_core::core_vocabulary::CoreVocabularyCatalog::classify_bundled(
            language_core::bundled_files::BundledFile::CoreAssemblyModel,
            name.as_str(syntax_trees),
        )
        .is_some();
    if !compiler_known {
        return Err(input.error_here(
            "`proposition` declarations are retired; name the formula with `let name(...): |proof|::Strict<0> = formula;`",
        ));
    }
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;

    Ok((
        PropositionDefinition {
            name,
            is_public: false,
            type_parameters: generic_parameters.type_parameters,
            parameters,
        },
        input,
    ))
}
