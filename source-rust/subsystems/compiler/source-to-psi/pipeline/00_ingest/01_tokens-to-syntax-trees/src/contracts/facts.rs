use crate::declarations::items::starts_following_item;
use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals_or_membership;
use crate::expressions::parse::parse_logical_proof_fact_expression_handle;
use crate::expressions::parse::parse_proof_fact_expression_handle;
use crate::token_input::cursor::{Input, parse_path_handle_span};
use crate::types::references::parse_domain_argument_handles;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
    TableMembershipExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{ProofFact, ProofMembershipFact};
use tokens::PunctuationKind;

fn copy_item_path_to_expression_path(
    syntax_trees: &mut SyntaxTrees,
    span: HandleSpan<Identifier>,
) -> HandleSpan<Identifier> {
    let mut copy = arena::HandleSpan::empty();
    let tables = &mut syntax_trees.tables;

    for member in tables.items.identifier_path_members(span) {
        copy.push_contiguous(
            tables
                .expressions
                .append_identifier_path_member(member.clone()),
        );
    }

    copy
}

pub(crate) fn parse_proof_facts_until<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    is_terminator: impl FnMut(Input<'tokens, 'source>) -> bool,
) -> Result<(HandleSpan<ProofFact>, Input<'tokens, 'source>), ParseError> {
    parse_proof_facts_until_with_machine_semicolon(syntax_trees, input, is_terminator, false)
}

pub(crate) fn parse_proof_facts_until_with_machine_semicolon<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut is_terminator: impl FnMut(Input<'tokens, 'source>) -> bool,
    machine_final_semicolon: bool,
) -> Result<(HandleSpan<ProofFact>, Input<'tokens, 'source>), ParseError> {
    parse_fact_list(
        syntax_trees,
        input,
        |input, _| is_terminator(input),
        machine_final_semicolon,
        false,
        false,
    )
}

pub(crate) fn parse_required_proof_facts_until<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut is_terminator: impl FnMut(Input<'tokens, 'source>) -> bool,
    machine_final_semicolon: bool,
) -> Result<(HandleSpan<ProofFact>, Input<'tokens, 'source>), ParseError> {
    parse_fact_list(
        syntax_trees,
        input,
        |input, _| is_terminator(input),
        machine_final_semicolon,
        false,
        true,
    )
}

pub(crate) fn parse_required_logical_proof_facts_until<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    is_terminator: impl FnMut(Input<'tokens, 'source>, bool) -> bool,
) -> Result<(HandleSpan<ProofFact>, Input<'tokens, 'source>), ParseError> {
    parse_fact_list(syntax_trees, input, is_terminator, true, true, true)
}

// Standalone membership facts also accept the established type-style spelling.
fn domain_argument_start<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> Result<Input<'tokens, 'source>, ParseError> {
    if input.at_expression_arguments() {
        input.take_punctuation(PunctuationKind::ColonColon, "::")
    } else {
        Ok(input)
    }
}

/// A qualified path can be a domain or the lower bound of a range. A chain
/// of domain applications ends at the fact boundary; a numeric expression
/// instead continues to the range separator, even when it uses `&` or `|`.
fn begins_domain_membership<'tokens, 'source>(
    mut input: Input<'tokens, 'source>,
    mut ends_fact: impl FnMut(Input<'tokens, 'source>) -> bool,
) -> Result<bool, ParseError> {
    while input.at_path_head() {
        let (_, mut rest) = input.take_path_head()?;
        while rest.at_path_member() {
            let (_, next) = rest.take_path_separator()?.take_identifier()?;
            rest = next;
        }
        rest = domain_argument_start(rest)?;
        if rest.at_punctuation(PunctuationKind::Less) {
            let Some(next) = rest.after_static_argument_list() else {
                // Let the domain argument parser diagnose the unfinished application.
                return Ok(true);
            };
            rest = next;
        }
        if rest.at_punctuation(PunctuationKind::Ampersand) {
            input = rest.take_punctuation(PunctuationKind::Ampersand, "&")?;
        } else if rest.at_punctuation(PunctuationKind::Pipe) {
            input = rest.take_punctuation(PunctuationKind::Pipe, "|")?;
        } else {
            return Ok(ends_fact(rest)
                || rest.at_punctuation(PunctuationKind::Comma)
                || rest.at_punctuation(PunctuationKind::Semicolon));
        }
    }
    Ok(false)
}

fn parse_fact_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut is_terminator: impl FnMut(Input<'tokens, 'source>, bool) -> bool,
    machine_final_semicolon: bool,
    logical_subject: bool,
    requires_first_fact: bool,
) -> Result<(HandleSpan<ProofFact>, Input<'tokens, 'source>), ParseError> {
    let mut input = input;
    let mut facts = arena::HandleSpan::empty();

    let mut after_separator = false;
    while (requires_first_fact && facts.is_empty()) || !is_terminator(input, after_separator) {
        after_separator = false;
        if input.is_empty() {
            return Err(input.error_here("expected proof fact terminator"));
        }

        let fact_input = input;
        let mut authored_facts = HandleSpan::empty();
        let (value, rest) = if logical_subject {
            parse_logical_proof_fact_expression_handle(syntax_trees, input)?
        } else {
            parse_proof_fact_expression_handle(syntax_trees, input)?
        };
        input = rest;

        let mut already_terminated = false;
        if input.at_contextual("in") {
            input = input.take_contextual("in")?;
            if begins_domain_membership(input, |end| is_terminator(end, false))? {
                let (first_domain, rest) = parse_path_handle_span(input, |member| {
                    syntax_trees.items.append_identifier_path_member(member)
                })?;
                let (first_arguments, rest) =
                    parse_domain_argument_handles(syntax_trees, domain_argument_start(rest)?)?;
                input = rest;

                if !matches!(
                    input.first_punctuation(),
                    Some(PunctuationKind::Ampersand | PunctuationKind::Pipe)
                ) {
                    let handle = syntax_trees.items.append_proof_fact(ProofFact::Membership(
                        ProofMembershipFact {
                            value,
                            domain: first_domain,
                            domain_arguments: first_arguments,
                        },
                    ));
                    authored_facts.push_contiguous(handle);
                    facts.push_contiguous(handle);
                } else {
                    const INLINE_MEMBERSHIP_CHAIN_CAPACITY: usize = 4;
                    type DomainEntry = (
                        BinaryOperator,
                        HandleSpan<Identifier>,
                        HandleSpan<syntax_trees::types::TypeReferenceHandle>,
                    );
                    let mut saw_pipe = false;
                    let mut inline_entries: [DomainEntry; INLINE_MEMBERSHIP_CHAIN_CAPACITY] = [
                        (BinaryOperator::And, first_domain, first_arguments),
                        (
                            BinaryOperator::And,
                            HandleSpan::empty(),
                            HandleSpan::empty(),
                        ),
                        (
                            BinaryOperator::And,
                            HandleSpan::empty(),
                            HandleSpan::empty(),
                        ),
                        (
                            BinaryOperator::And,
                            HandleSpan::empty(),
                            HandleSpan::empty(),
                        ),
                    ];
                    let mut inline_count: usize = 1;
                    let mut overflow_entries: Vec<DomainEntry> = Vec::new();

                    while let Some(punctuation) = input.first_punctuation() {
                        let (operator, rest) = match punctuation {
                            PunctuationKind::Ampersand => (
                                BinaryOperator::And,
                                input.take_punctuation(PunctuationKind::Ampersand, "&")?,
                            ),
                            PunctuationKind::Pipe => {
                                saw_pipe = true;
                                (
                                    BinaryOperator::Or,
                                    input.take_punctuation(PunctuationKind::Pipe, "|")?,
                                )
                            }
                            _ => break,
                        };
                        let (domain, rest) = parse_path_handle_span(rest, |member| {
                            syntax_trees.items.append_identifier_path_member(member)
                        })?;
                        let (domain_arguments, rest) = parse_domain_argument_handles(
                            syntax_trees,
                            domain_argument_start(rest)?,
                        )?;
                        input = rest;
                        let entry = (operator, domain, domain_arguments);
                        if inline_count < INLINE_MEMBERSHIP_CHAIN_CAPACITY {
                            inline_entries[inline_count] = entry;
                            inline_count += 1;
                        } else {
                            overflow_entries.push(entry);
                        }
                    }

                    if saw_pipe {
                        let (_, initial_domain, initial_arguments) = inline_entries[0];
                        let initial_expression_domain =
                            copy_item_path_to_expression_path(syntax_trees, initial_domain);
                        let mut chain_expression = syntax_trees.expressions.insert(
                            ExpressionNode::Membership(TableMembershipExpression {
                                value,
                                domain: initial_expression_domain,
                                domain_arguments: initial_arguments,
                            }),
                        );
                        for &(operator, domain, domain_arguments) in inline_entries[1..inline_count]
                            .iter()
                            .chain(overflow_entries.iter())
                        {
                            let expression_domain =
                                copy_item_path_to_expression_path(syntax_trees, domain);
                            let membership = syntax_trees.expressions.insert(
                                ExpressionNode::Membership(TableMembershipExpression {
                                    value,
                                    domain: expression_domain,
                                    domain_arguments,
                                }),
                            );
                            chain_expression = syntax_trees.expressions.insert(
                                ExpressionNode::Binary(TableBinaryExpression {
                                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                                    negation: false,
                                    left: chain_expression,
                                    operator,
                                    right: membership,
                                }),
                            );
                        }
                        let handle = syntax_trees
                            .items
                            .append_proof_fact(ProofFact::Expression(chain_expression));
                        authored_facts.push_contiguous(handle);
                        facts.push_contiguous(handle);
                    } else {
                        for &(_, domain, domain_arguments) in inline_entries[..inline_count]
                            .iter()
                            .chain(overflow_entries.iter())
                        {
                            let handle = syntax_trees.items.append_proof_fact(
                                ProofFact::Membership(ProofMembershipFact {
                                    value,
                                    domain,
                                    domain_arguments,
                                }),
                            );
                            authored_facts.push_contiguous(handle);
                            facts.push_contiguous(handle);
                        }
                    }
                }
            } else {
                let (start, rest) = parse_expression_handle_without_struct_literals_or_membership(
                    syntax_trees,
                    input,
                )?;
                let (end_inclusive, rest) = match rest.first_punctuation() {
                    Some(PunctuationKind::DotDotEqual) => (
                        true,
                        rest.take_punctuation(PunctuationKind::DotDotEqual, "..=")?,
                    ),
                    Some(PunctuationKind::DotDot) => {
                        (false, rest.take_punctuation(PunctuationKind::DotDot, "..")?)
                    }
                    _ => {
                        return Err(
                            rest.error_here("`in` range proof facts require a range separator")
                        );
                    }
                };
                let (end, rest) = parse_expression_handle_without_struct_literals_or_membership(
                    syntax_trees,
                    rest,
                )?;
                input = rest;
                let range_fact =
                    range_membership_expression(syntax_trees, value, start, end, end_inclusive);
                let handle = syntax_trees
                    .items
                    .append_proof_fact(ProofFact::Expression(range_fact));
                authored_facts.push_contiguous(handle);
                facts.push_contiguous(handle);
            }
        } else {
            let expression = if input.at_name_like() {
                if is_terminator(input, false) {
                    already_terminated = true;
                    value
                } else {
                    let (predicate, rest) = input.take_identifier()?;
                    input = rest;
                    syntax_trees
                        .expressions
                        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                            callee: ExpressionHandle::invalid(),
                            target_is_static: false,
                            receiver: value,
                            target: predicate,
                            lifetime_arguments: Box::default(),
                            machine_arguments: Box::default(),
                            arguments: HandleSpan::empty(),
                            evidence_arguments: Box::default(),
                            operational_acknowledgement: Default::default(),
                        })))
                }
            } else {
                value
            };
            let handle = syntax_trees
                .items
                .append_proof_fact(ProofFact::Expression(expression));
            authored_facts.push_contiguous(handle);
            facts.push_contiguous(handle);
        }

        let authored_source_span = fact_input.source_span_until(input);
        for row_offset in 0..authored_facts.count() {
            syntax_trees.items.set_proof_fact_source_span(
                authored_facts.handle_at(row_offset),
                authored_source_span,
            );
        }

        if already_terminated || is_terminator(input, false) {
            continue;
        }
        match input.first_punctuation() {
            Some(PunctuationKind::Semicolon) => {
                let after = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
                if machine_final_semicolon
                    && (after.is_empty() || starts_following_item(syntax_trees, after))
                {
                    break;
                }
                after_separator = true;
                input = after;
            }
            Some(PunctuationKind::Comma) => {
                after_separator = true;
                input = input.take_punctuation(PunctuationKind::Comma, ",")?;
            }
            _ => {
                return Err(input.error_here("expected `;`, `,`, or end of proof facts"));
            }
        }
    }

    Ok((facts, input))
}

fn range_membership_expression(
    syntax_trees: &mut SyntaxTrees,
    value: ExpressionHandle,
    start: ExpressionHandle,
    end: ExpressionHandle,
    end_inclusive: bool,
) -> ExpressionHandle {
    let lower = syntax_trees
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
            left: value,
            operator: BinaryOperator::GreaterOrEqual,
            right: start,
        }));
    let upper = syntax_trees
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
            left: value,
            operator: if end_inclusive {
                BinaryOperator::LessOrEqual
            } else {
                BinaryOperator::Less
            },
            right: end,
        }));
    syntax_trees
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
            left: lower,
            operator: BinaryOperator::And,
            right: upper,
        }))
}
