// Parses `satisfies Trait::member` clauses on machines and trait applications
// (`Trait<'a, T>`) shared by conformances and quotient equivalences.

use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::{TypeList, parse_optional_lifetime, parse_type_list};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::SatisfiesClause;
use syntax_trees::types::TypeReferenceHandle;
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_satisfies_traits<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<SatisfiesClause>> {
    if !input.at_contextual("satisfies") {
        return Ok((HandleSpan::empty(), input));
    }

    let input = input.take_contextual("satisfies")?;

    let ((trait_name, lifetime_arguments, arguments), rest) =
        parse_conformance_trait_application(syntax_trees, input)?;

    if !rest.at_punctuation(PunctuationKind::ColonColon) {
        return Err(rest.error_here(format!(
            "bare `satisfies {}` on a machine is retired; bind one exact requirement as `satisfies {}::requirement`",
            trait_name.as_str(syntax_trees),
            trait_name.as_str(syntax_trees),
        )));
    }
    let rest = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
    let (member, rest) = rest.take_identifier()?;
    let (alias, rest) = if rest.at_keyword(KeywordKind::As) {
        let (name, rest) = rest
            .take_keyword(KeywordKind::As, "as")?
            .take_identifier()?;
        (Some(name), rest)
    } else {
        (None, rest)
    };
    if rest.at_contextual("via") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "`via` native bindings are retired; bind native realizations with `Build::bind_native` in `build.omg`",
            rest.current_source_span(),
        ));
    }

    if rest.at_punctuation(PunctuationKind::Comma) || rest.at_contextual("satisfies") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "a machine can declare at most one requirement; bind multiple requirements with a selection row or `(machine satisfies Trait::member)`",
            rest.current_source_span(),
        ));
    }

    let handle = syntax_trees.items.append_satisfies_clause(SatisfiesClause {
        trait_name,
        lifetime_arguments,
        arguments,
        requirement: Some(member),
        alias,
        via: None,
        via_expression: syntax_trees::expression::ExpressionHandle::invalid(),
        via_keyword_source_span: None,
    });
    Ok((HandleSpan::from_parts(handle, 1), rest))
}

pub(crate) fn parse_conformance_trait_application<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (Identifier, Vec<Identifier>, HandleSpan<TypeReferenceHandle>)> {
    let (trait_name, mut rest) = input.take_path_head()?;
    let mut lifetime_arguments = Vec::new();
    if !rest.at_punctuation(PunctuationKind::Less) {
        return Ok(((trait_name, lifetime_arguments, HandleSpan::empty()), rest));
    }
    rest = rest.take_punctuation(PunctuationKind::Less, "<")?;
    while let (Some(lifetime), after_lifetime) = parse_optional_lifetime(rest)? {
        lifetime_arguments.push(lifetime);
        let Some(next) = after_lifetime.take_comma()? else {
            let rest = after_lifetime.take_punctuation(PunctuationKind::Greater, ">")?;
            return Ok(((trait_name, lifetime_arguments, HandleSpan::empty()), rest));
        };
        rest = next;
    }
    let (arguments, rest) = parse_type_list(syntax_trees, rest, TypeList::TraitArguments)?;
    Ok(((trait_name, lifetime_arguments, arguments), rest))
}
