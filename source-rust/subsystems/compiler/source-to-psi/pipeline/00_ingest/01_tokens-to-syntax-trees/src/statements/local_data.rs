use crate::expressions::parse::parse_expression_handle;
use crate::statements::expressions::expression_handle_to_statement_call;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::parse_binding_type_reference;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, TableIndexedExpression, TableMemberExpression,
};
use syntax_trees::statement::{StatementHandle, StatementNode, TableLocalData};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_discard_statement_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StatementHandle> {
    let expression_start = input.take_punctuation(PunctuationKind::Equal, "=")?;
    let (expression, after_expression) = parse_expression_handle(syntax_trees, expression_start)?;
    let after_statement = after_expression.take_punctuation(PunctuationKind::Semicolon, ";")?;

    let Some(mut call) = expression_handle_to_statement_call(syntax_trees, expression) else {
        return Err(expression_start
            .error_here("`_ =` discards a call result; only a call can follow `_ =`"));
    };
    call.discards_result = true;

    Ok((
        syntax_trees.statements.insert(StatementNode::Call(call)),
        after_statement,
    ))
}

pub(crate) fn parse_if_transition_statement_handle<'tokens, 'source>(
    _syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StatementHandle> {
    Err(input.error_here(
        "the `if` statement is retired; dispatch is `transition <guard> { true -> ..., _ -> ... }` \
         (every arm set must provably cover all cases)",
    ))
}

pub(crate) fn copy_compound_assignment_target(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
) -> Option<ExpressionHandle> {
    let copy = match syntax_trees.expressions.expression(expression) {
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            let path = *members;
            ExpressionNode::Name {
                members: syntax_trees
                    .expressions
                    .copy_identifier_path_prefix(path, path.len()),
                application: None,
            }
        }
        ExpressionNode::Member(member) => {
            let receiver_handle = member.receiver;
            let access_source_span = member.access_source_span;
            let qualifier = member.qualifier.clone();
            let member_name = member.member.clone();
            let position = member.position;
            let case_variant = member.case_variant.clone();
            let receiver = copy_compound_assignment_target(syntax_trees, receiver_handle)?;
            ExpressionNode::Member(TableMemberExpression {
                receiver,
                access_source_span,
                qualifier,
                member: member_name,
                position,
                case_variant,
            })
        }
        ExpressionNode::Indexed(indexed) => {
            let collection_handle = indexed.collection;
            let index_handle = indexed.index;
            let collection = copy_compound_assignment_target(syntax_trees, collection_handle)?;
            let index = copy_stable_compound_assignment_index(syntax_trees, index_handle)?;
            ExpressionNode::Indexed(TableIndexedExpression { collection, index })
        }
        _ => return None,
    };

    Some(syntax_trees.expressions.insert(copy))
}

fn copy_stable_compound_assignment_index(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
) -> Option<ExpressionHandle> {
    let copy = match syntax_trees.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => ExpressionNode::Boolean(*value),
        ExpressionNode::Integer(value) => ExpressionNode::Integer(value.clone()),
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            let path = *members;
            ExpressionNode::Name {
                members: syntax_trees
                    .expressions
                    .copy_identifier_path_prefix(path, path.len()),
                application: None,
            }
        }
        ExpressionNode::Member(member) => {
            let receiver_handle = member.receiver;
            let access_source_span = member.access_source_span;
            let qualifier = member.qualifier.clone();
            let member_name = member.member.clone();
            let position = member.position;
            let case_variant = member.case_variant.clone();
            let receiver = copy_compound_assignment_target(syntax_trees, receiver_handle)?;
            ExpressionNode::Member(TableMemberExpression {
                receiver,
                access_source_span,
                qualifier,
                member: member_name,
                position,
                case_variant,
            })
        }
        _ => return None,
    };

    Some(syntax_trees.expressions.insert(copy))
}

pub(crate) fn parse_local_data<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(TableLocalData, Input<'tokens, 'source>)>, crate::ParseError> {
    let declared_with_let = input.at_keyword(KeywordKind::Let);
    let input = if declared_with_let {
        input.take_keyword(KeywordKind::Let, "let")?
    } else {
        input
    };
    let (is_mutable, after_modifier) = input.take_binding_mutability()?;
    if declared_with_let && is_mutable {
        return Err(input.error_here("declare a writable local with `mutable name: T`"));
    }
    let input = after_modifier;
    if !declared_with_let && !is_mutable {
        return Ok(None);
    }
    let (name, input) = input.take_identifier()?;
    let (relevance, input) =
        crate::parameters::relevance::parse_binding_relevance_brackets(input, "local")?;
    if !input.at_punctuation(PunctuationKind::Colon) {
        return Err(input.error_here_with_kind(
            crate::ParseRefusalKind::MissingLocalTypeAnnotation,
            "a named local must declare its type",
        ));
    }
    let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
    let (type_reference, input) = parse_binding_type_reference(syntax_trees, input)?;
    let (initial_value, input) = if input.at_punctuation(PunctuationKind::Equal) {
        let input = input.take_punctuation(PunctuationKind::Equal, "=")?;
        let (expression, input) = parse_expression_handle(syntax_trees, input)?;
        (expression, input)
    } else {
        (ExpressionHandle::invalid(), input)
    };
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;

    Ok(Some((
        TableLocalData {
            role: language_core::LocalBindingRole::Value,
            name,
            type_reference,
            initial_value,
            is_mutable,
            relevance,
            pattern_fields: Default::default(),
        },
        input,
    )))
}
