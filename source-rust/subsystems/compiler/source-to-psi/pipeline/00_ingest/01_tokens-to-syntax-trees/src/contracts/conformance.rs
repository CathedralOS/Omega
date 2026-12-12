use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::parse_static_argument_reference;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::SatisfiesClause;
use syntax_trees::types::TypeReferenceHandle;
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_satisfies_traits<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<SatisfiesClause>> {
    if !input.at_contextual("satisfies") {
        return Ok((HandleSpan::empty(), input));
    }

    input = input.take_contextual("satisfies")?;
    let mut clauses = arena::HandleSpan::empty();

    let ((trait_name, lifetime_arguments, arguments), mut rest) =
        crate::contracts::conformance::parse_conformance_trait_application(syntax_trees, input)?;

    if !rest.at_punctuation(PunctuationKind::ColonColon) {
        return Err(rest.error_here(format!(
            "bare `satisfies {}` on a machine is retired; bind one exact requirement as `satisfies {}::requirement`",
            trait_name.as_str(syntax_trees),
            trait_name.as_str(syntax_trees),
        )));
    }
    let next = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
    let (member, next) = next.take_identifier()?;
    let requirement = Some(member);
    rest = next;
    let mut alias = None;
    if rest.at_keyword(KeywordKind::As) {
        let next = rest.take_keyword(KeywordKind::As, "as")?;
        let (name, next) = next.take_identifier()?;
        alias = Some(name);
        rest = next;
    }
    if rest.at_contextual("via") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "`via` native bindings are retired; bind native realizations with `Build::bind_native` in `build.omg`",
            rest.current_source_span(),
        ));
    }

    let handle = syntax_trees.items.append_satisfies_clause(SatisfiesClause {
        trait_name,
        lifetime_arguments,
        arguments,
        requirement,
        alias,
        via: None,
        via_expression: syntax_trees::expression::ExpressionHandle::invalid(),
        via_keyword_source_span: None,
    });
    clauses.push_contiguous(handle);
    input = rest;
    if input.at_punctuation(PunctuationKind::Comma) || input.at_contextual("satisfies") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "a machine can declare at most one requirement; bind multiple requirements with a selection row or `(machine satisfies Trait::member)`",
            input.current_source_span(),
        ));
    }

    Ok((clauses, input))
}

pub(crate) fn parse_conformance_trait_application<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (Identifier, Vec<Identifier>, HandleSpan<TypeReferenceHandle>)> {
    let (trait_name, mut rest) = input.take_path_head()?;
    let mut lifetime_arguments = Vec::new();
    let trait_arguments = if rest.at_punctuation(PunctuationKind::Less) {
        rest = rest.take_punctuation(PunctuationKind::Less, "<")?;
        let mut arguments = Vec::new();
        let mut saw_non_lifetime = false;
        loop {
            if rest.at_punctuation(PunctuationKind::Apostrophe) {
                if saw_non_lifetime {
                    return Err(rest.error_here(
                        "lifetime arguments precede type, const, and machine arguments",
                    ));
                }
                rest = rest.take_punctuation(PunctuationKind::Apostrophe, "'")?;
                let (lifetime, next) = rest.take_identifier()?;
                lifetime_arguments.push(lifetime);
                rest = next;
            } else {
                saw_non_lifetime = true;
                let (argument, next) = parse_static_argument_reference(syntax_trees, rest)?;
                arguments.push(argument);
                rest = next;
            }
            if rest.at_punctuation(PunctuationKind::Comma) {
                rest = rest.take_punctuation(PunctuationKind::Comma, ",")?;
                continue;
            }
            rest = rest.take_punctuation(PunctuationKind::Greater, ">")?;
            break;
        }
        if arguments.is_empty() {
            HandleSpan::empty()
        } else {
            syntax_trees
                .type_references
                .insert_type_reference_handles(arguments)
        }
    } else {
        HandleSpan::empty()
    };
    Ok(((trait_name, lifetime_arguments, trait_arguments), rest))
}
