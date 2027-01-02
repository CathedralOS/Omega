// Parses top-level `let` and `boundary let` mathematical bindings, dependent-arrow
// binders, and right-associative mathematical types.

use crate::expressions::parse::{ListKind, parse_expression_handle, parse_expression_list};
use crate::parameters::generics::{GenericParameterSyntax, parse_generic_parameters};
use crate::parameters::relevance::parse_binding_relevance_brackets;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::parse_type_reference_handle;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    MathematicalDefinition, MathematicalDefinitionBody, MathematicalParameterNode,
    MathematicalTypeHandle, MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceHandle;
use tokens::PunctuationKind;

pub(crate) fn parse_let_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    boundary: bool,
) -> ParseResult<'tokens, 'source, MathematicalDefinition> {
    let (name, input) = input.take_identifier()?;
    let (generics, input) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::MathematicalDefinition,
    )?;
    if !generics.lifetime_parameters.is_empty() {
        return Err(input.error_here(
            "a mathematical `let` takes no lifetime parameters; universe binders are \
             value-shaped `u: core::Level` entries in the same telescope",
        ));
    }

    let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut parameters = arena::HandleSpan::empty();
    let mut input = input;
    if !input.at_punctuation(PunctuationKind::RightParen) {
        loop {
            let (parameter, rest) = parse_mathematical_parameter(syntax_trees, input)?;
            let handle = syntax_trees.items.insert_mathematical_parameter(parameter);
            let handle = syntax_trees
                .items
                .append_mathematical_parameter_handle(handle);
            parameters.push_contiguous(handle);
            input = rest;
            let Some(next) = input.take_comma()? else {
                break;
            };
            input = next;
        }
    }
    let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;

    let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
    let (result, input) = parse_mathematical_type(syntax_trees, input)?;

    if boundary {
        let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
        return Ok((
            MathematicalDefinition {
                name,
                type_parameters: generics.type_parameters,
                parameters,
                result,
                body: MathematicalDefinitionBody::Assumption,
                ..Default::default()
            },
            input,
        ));
    }

    if input.at_punctuation(PunctuationKind::Semicolon) {
        return Err(input.error_here(
            "a top-level `let` needs a body: `= term;`. The bodyless assumption form \
             is spelled `boundary let`",
        ));
    }
    let mut input = input.take_punctuation(PunctuationKind::Equal, "=")?;
    let mut arrow_binders = arena::HandleSpan::empty();
    while let Some((parameter, rest)) = try_parse_dependent_arrow_binder(syntax_trees, input) {
        let handle = syntax_trees.items.insert_mathematical_parameter(parameter);
        let handle = syntax_trees
            .items
            .append_mathematical_parameter_handle(handle);
        arrow_binders.push_contiguous(handle);
        input = rest;
    }
    let (term, input) = parse_expression_handle(syntax_trees, input)?;
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    let body = if arrow_binders.is_empty() {
        MathematicalDefinitionBody::Definition(term)
    } else {
        MathematicalDefinitionBody::DependentArrow {
            binders: arrow_binders,
            body: term,
        }
    };
    let (executable_parameters, executable_statements) = match body {
        MathematicalDefinitionBody::Definition(expression) if expression.is_valid() => {
            let mut exec_params = arena::HandleSpan::empty();
            let math_params: Vec<_> = syntax_trees
                .items
                .mathematical_parameters(parameters)
                .to_vec();
            for math_param_handle in math_params {
                let math_param = syntax_trees
                    .items
                    .mathematical_parameter(math_param_handle)
                    .clone();
                let type_reference = match syntax_trees.items.mathematical_type(math_param.ty) {
                    MathematicalTypeNode::Ordinary(type_ref) => *type_ref,
                    MathematicalTypeNode::Arrow { .. }
                    | MathematicalTypeNode::Application { .. } => TypeReferenceHandle::invalid(),
                };
                let state_param = syntax_trees.items.insert_state_parameter_node(
                    syntax_trees::item::StateParameterNode {
                        name: math_param.name,
                        type_reference,
                        is_const: false,
                        is_mutable: false,
                        relevance: math_param.relevance,
                    },
                );
                let handle = syntax_trees
                    .items
                    .append_state_parameter_handle(state_param);
                exec_params.push_contiguous(handle);
            }
            let statement =
                syntax_trees
                    .statements
                    .insert(syntax_trees::statement::StatementNode::Expression(
                        expression,
                    ));
            let stmt_handle = syntax_trees.items.append_statement_handle(statement);
            let mut exec_stmts = arena::HandleSpan::empty();
            exec_stmts.push_contiguous(stmt_handle);
            (exec_params, exec_stmts)
        }
        MathematicalDefinitionBody::Definition(_)
        | MathematicalDefinitionBody::DependentArrow { .. }
        | MathematicalDefinitionBody::Assumption => {
            (arena::HandleSpan::empty(), arena::HandleSpan::empty())
        }
    };
    Ok((
        MathematicalDefinition {
            name,
            type_parameters: generics.type_parameters,
            parameters,
            result,
            executable_parameters,
            executable_statements,
            body,
            ..Default::default()
        },
        input,
    ))
}

// Speculatively parses a `(name: T) ->` prefix on a mathematical equation body
// and rewinds the arena checkpoint if no `->` follows, leaving parenthesized
// expressions intact.
pub(crate) fn try_parse_dependent_arrow_binder<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Option<(MathematicalParameterNode, Input<'tokens, 'source>)> {
    if !input.at_punctuation(PunctuationKind::LeftParen) {
        return None;
    }
    let after_paren = input
        .take_punctuation(PunctuationKind::LeftParen, "(")
        .ok()?;
    if !after_paren.at_identifier() {
        return None;
    }
    let (name, after_name) = after_paren.take_identifier().ok()?;
    let (relevance, after_relevance) =
        parse_binding_relevance_brackets(after_name, "parameter").ok()?;
    if !after_relevance.at_punctuation(PunctuationKind::Colon) {
        return None;
    }
    let after_colon = after_relevance
        .take_punctuation(PunctuationKind::Colon, ":")
        .ok()?;

    let checkpoint = syntax_trees.append_checkpoint();
    let parsed = (|| {
        let (ty, after_type) = parse_mathematical_type(syntax_trees, after_colon).ok()?;
        if !after_type.at_punctuation(PunctuationKind::RightParen) {
            return None;
        }
        let after_rparen = after_type
            .take_punctuation(PunctuationKind::RightParen, ")")
            .ok()?;
        if !after_rparen.at_punctuation(PunctuationKind::Arrow) {
            return None;
        }
        let rest = after_rparen
            .take_punctuation(PunctuationKind::Arrow, "->")
            .ok()?;
        Some((
            MathematicalParameterNode {
                name,
                relevance,
                ty,
            },
            rest,
        ))
    })();
    if parsed.is_none() {
        syntax_trees.rewind_appended(checkpoint);
    }
    parsed
}

fn parse_mathematical_parameter<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, MathematicalParameterNode> {
    let (name, input) = input.take_identifier()?;
    let (relevance, input) = parse_binding_relevance_brackets(input, "parameter")?;
    let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
    let (ty, input) = parse_mathematical_type(syntax_trees, input)?;
    Ok((
        MathematicalParameterNode {
            name,
            relevance,
            ty,
        },
        input,
    ))
}

#[derive(Clone, Copy)]
pub(crate) enum TypeReferenceMode {
    Ordinary,
    BindingAnnotation,
    AllowingBorrow,
}

fn parse_type_reference_with_mode<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mode: TypeReferenceMode,
) -> ParseResult<'tokens, 'source, syntax_trees::types::TypeReferenceHandle> {
    match mode {
        TypeReferenceMode::Ordinary => parse_type_reference_handle(syntax_trees, input),
        TypeReferenceMode::BindingAnnotation => {
            crate::types::references::parse_binding_type_reference(syntax_trees, input)
        }
        TypeReferenceMode::AllowingBorrow => {
            crate::types::references::parse_type_reference_handle_allowing_borrow(
                syntax_trees,
                input,
            )
        }
    }
}

pub(crate) fn parse_mathematical_type<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, MathematicalTypeHandle> {
    parse_mathematical_type_with_mode(syntax_trees, input, TypeReferenceMode::Ordinary)
}

pub(crate) fn parse_mathematical_type_with_mode<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mode: TypeReferenceMode,
) -> ParseResult<'tokens, 'source, MathematicalTypeHandle> {
    let outer_depth = input.depth();
    let outer_call_depth = input.call_depth();
    let input = input.deepen()?.deepen_call()?;
    let (handle, rest) = parse_mathematical_type_inner(syntax_trees, input, mode)?;
    Ok((
        handle,
        rest.with_depth(outer_depth)
            .with_call_depth(outer_call_depth),
    ))
}

fn parse_mathematical_type_inner<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mode: TypeReferenceMode,
) -> ParseResult<'tokens, 'source, MathematicalTypeHandle> {
    let ((binder, domain), input) = parse_arrow_domain(syntax_trees, input, mode)?;
    if input.at_punctuation(PunctuationKind::Arrow) {
        let input = input.take_punctuation(PunctuationKind::Arrow, "->")?;
        let (codomain, rest) = parse_mathematical_type_with_mode(syntax_trees, input, mode)?;
        let handle = syntax_trees
            .items
            .insert_mathematical_type(MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            });
        return Ok((handle, rest));
    }
    if binder.is_some() {
        return Err(input.error_here("a named domain binder `(x: T)` must be followed by `->`"));
    }
    Ok((domain, input))
}

fn parse_arrow_domain<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mode: TypeReferenceMode,
) -> ParseResult<'tokens, 'source, (Option<Identifier>, MathematicalTypeHandle)> {
    if !input.at_punctuation(PunctuationKind::LeftParen) {
        let checkpoint = syntax_trees.append_checkpoint();
        let (mut type_reference, mut rest) =
            parse_type_reference_with_mode(syntax_trees, input, mode)?;
        if rest.at_punctuation(PunctuationKind::Dot) {
            syntax_trees.rewind_appended(checkpoint);
            let (expression, expr_rest) = parse_expression_handle(syntax_trees, input)?;
            type_reference = syntax_trees.type_references.insert(
                syntax_trees::types::TypeReferenceNode::ConstExpression(expression),
            );
            rest = expr_rest;
        } else if rest.at_expression_arguments() {
            syntax_trees.rewind_appended(checkpoint);
            if let Some((selection, selection_rest)) =
                crate::expressions::postfix::parse_name_selection(
                    syntax_trees,
                    input,
                    crate::expressions::postfix::SelectionPosition::Argument,
                )?
            {
                type_reference = syntax_trees.type_references.insert(
                    syntax_trees::types::TypeReferenceNode::StaticSelection(std::sync::Arc::new(
                        selection,
                    )),
                );
                rest = selection_rest;
            } else {
                let (fallback_reference, fallback_rest) =
                    parse_type_reference_with_mode(syntax_trees, input, mode)?;
                type_reference = fallback_reference;
                rest = fallback_rest;
            }
        }
        let handle = syntax_trees
            .items
            .insert_mathematical_type(MathematicalTypeNode::Ordinary(type_reference));
        let (domain, rest) = fold_type_applications(syntax_trees, handle, rest)?;
        return Ok(((None, domain), rest));
    }

    let after_paren = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    if after_paren.at_punctuation(PunctuationKind::RightParen) {
        let rest = after_paren.take_punctuation(PunctuationKind::RightParen, ")")?;
        let type_reference = syntax_trees.type_references.insert_unit();
        let handle = syntax_trees
            .items
            .insert_mathematical_type(MathematicalTypeNode::Ordinary(type_reference));
        let (domain, rest) = fold_type_applications(syntax_trees, handle, rest)?;
        return Ok(((None, domain), rest));
    }

    if after_paren.at_identifier() {
        let (binder, after_name) = after_paren.take_identifier()?;
        if after_name.at_punctuation(PunctuationKind::Colon) {
            let after_colon = after_name.take_punctuation(PunctuationKind::Colon, ":")?;
            let (domain, after_domain) =
                parse_mathematical_type_with_mode(syntax_trees, after_colon, mode)?;
            if after_domain.at_punctuation(PunctuationKind::Comma) {
                return Err(after_domain.error_here(
                    "a dependent binder names one domain type; curry further parameters \
                     through nested `->` domains, not a comma list",
                ));
            }
            let rest = after_domain.take_punctuation(PunctuationKind::RightParen, ")")?;
            return Ok(((Some(binder), domain), rest));
        }
    }

    let (inner, after_inner) = parse_mathematical_type_with_mode(syntax_trees, after_paren, mode)?;
    let rest = after_inner.take_punctuation(PunctuationKind::RightParen, ")")?;
    let (domain, rest) = fold_type_applications(syntax_trees, inner, rest)?;
    Ok(((None, domain), rest))
}

fn fold_type_applications<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut domain: MathematicalTypeHandle,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, MathematicalTypeHandle> {
    while input.at_punctuation(PunctuationKind::LeftParen) {
        let (arguments, rest) =
            parse_expression_list(syntax_trees, input, ListKind::TypeApplication)?;
        domain = syntax_trees
            .items
            .insert_mathematical_type(MathematicalTypeNode::Application {
                callee: domain,
                arguments,
            });
        input = rest;
    }
    Ok((domain, input))
}
