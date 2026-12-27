// Parses proof-fact lists for contracts and domains, separating domain
// conjunctions, disjunctions, numeric ranges, and postfix predicates.

use crate::declarations::items::starts_following_item;
use crate::errors::parse_error::ParseError;
use crate::expressions::membership::{MembershipForm, parse_membership_chain};
use crate::expressions::parse::parse_expression_handle_without_struct_literals_or_membership;
use crate::expressions::parse::parse_logical_proof_fact_expression_handle;
use crate::expressions::parse::parse_proof_fact_expression_handle;
use crate::token_input::cursor::{Input, parse_path_handle_span};
use crate::types::references::parse_domain_argument_handles;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
};
use syntax_trees::item::{ProofFact, ProofMembershipFact};
use tokens::PunctuationKind;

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

enum FactMembership {
    Range,        // `x in lo..hi` or `x in lo..=hi`, lowered to a conjunction of inequalities.
    Conjunction,  // `x in A & B`, emitted as one `ProofFact::Membership` row per domain.
    Alternatives, // `x in A | B` (or mixed `&`/`|`), parsed as a boolean membership expression.
}

/// A qualified path can be a domain or the lower bound of a range. A chain
/// of domain applications ends at the fact boundary; a numeric expression
/// instead continues to the range separator, even when it uses `&` or `|`.
fn fact_membership<'tokens, 'source>(
    mut input: Input<'tokens, 'source>,
    mut ends_fact: impl FnMut(Input<'tokens, 'source>) -> bool,
) -> Result<FactMembership, ParseError> {
    let mut form = FactMembership::Conjunction;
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
                return Ok(form);
            };
            rest = next;
        }
        if rest.at_punctuation(PunctuationKind::Ampersand) {
            input = rest.take_punctuation(PunctuationKind::Ampersand, "&")?;
        } else if rest.at_punctuation(PunctuationKind::Pipe) {
            form = FactMembership::Alternatives;
            input = rest.take_punctuation(PunctuationKind::Pipe, "|")?;
        } else {
            return Ok(
                if ends_fact(rest)
                    || rest.at_punctuation(PunctuationKind::Comma)
                    || rest.at_punctuation(PunctuationKind::Semicolon)
                {
                    form
                } else {
                    FactMembership::Range
                },
            );
        }
    }
    Ok(FactMembership::Range)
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
            // The range lookahead already visits every connector. Use that
            // decision to append paths directly to their owning table.
            match fact_membership(input, |end| is_terminator(end, false))? {
                FactMembership::Alternatives => {
                    let (expression, rest) =
                        parse_membership_chain(syntax_trees, value, input, MembershipForm::Proof)?;
                    input = rest;
                    let handle = syntax_trees
                        .items
                        .append_proof_fact(ProofFact::Expression(expression));
                    authored_facts.push_contiguous(handle);
                    facts.push_contiguous(handle);
                }
                FactMembership::Conjunction => loop {
                    let (domain, rest) = parse_path_handle_span(input, |member| {
                        syntax_trees.items.append_identifier_path_member(member)
                    })?;
                    let (domain_arguments, rest) =
                        parse_domain_argument_handles(syntax_trees, domain_argument_start(rest)?)?;
                    let handle = syntax_trees.items.append_proof_fact(ProofFact::Membership(
                        ProofMembershipFact {
                            value,
                            domain,
                            domain_arguments,
                        },
                    ));
                    authored_facts.push_contiguous(handle);
                    facts.push_contiguous(handle);
                    input = rest;
                    if !input.at_punctuation(PunctuationKind::Ampersand) {
                        break;
                    }
                    input = input.take_punctuation(PunctuationKind::Ampersand, "&")?;
                },
                FactMembership::Range => {
                    let (start, rest) =
                        parse_expression_handle_without_struct_literals_or_membership(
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
                    let (end, rest) =
                        parse_expression_handle_without_struct_literals_or_membership(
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
            }
        } else {
            let expression = if input.at_name_like() {
                if is_terminator(input, false) {
                    already_terminated = true;
                    value
                } else {
                    let (predicate, rest) = input.take_identifier()?;
                    input = rest;
                    syntax_trees.expressions.insert_spanned(
                        ExpressionNode::Call(syntax_trees::expression::CallRow::new(
                            TableCallExpression {
                                callee: ExpressionHandle::invalid(),
                                target_is_static: false,
                                is_runtime_invoke: false,
                                receiver: value,
                                target: predicate,
                                lifetime_arguments: Default::default(),
                                machine_arguments: Default::default(),
                                arguments: HandleSpan::empty(),
                                evidence_arguments: Default::default(),
                                operational_acknowledgement: Default::default(),
                            },
                        )),
                        Default::default(),
                    )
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

        // A conjunction like `x in A & B` expands to multiple `ProofFact` rows,
        // but diagnostics attribute all of them to the same authored fact span.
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
