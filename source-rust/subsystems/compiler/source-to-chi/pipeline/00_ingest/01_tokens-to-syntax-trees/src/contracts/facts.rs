// Parses proof-fact lists for contracts and domains, lifting top-level
// conjunctive domain membership chains (`x in A & B`) into `ProofFact::Membership`
// rows while preserving unified expression precedence everywhere.

use crate::declarations::items::starts_following_item;
use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_logical_proof_fact_expression_handle;
use crate::expressions::parse::parse_proof_fact_expression_handle;
use crate::token_input::cursor::Input;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableCallExpression,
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

/// Collects a top-level bare `value in A & B` membership chain produced by
/// `expressions::membership::parse_membership_chain`.
///
/// Distinguishes `x in A & B` from `(x in A & B)` by requiring the rightmost
/// membership test's source span to reach the end of the authored fact, and
/// distinguishes `x in A & B` from `x in A && x in B` by checking that every
/// connector `Binary(And)` has an empty span and every leaf shares the exact
/// same `value` handle.
fn collect_top_level_membership_conjunction(
    syntax_trees: &SyntaxTrees,
    root: ExpressionHandle,
    fact_end: usize,
    out: &mut Vec<(
        ExpressionHandle,
        HandleSpan<syntax_trees::identifier::Identifier>,
        HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    )>,
) -> bool {
    fn walk(
        syntax_trees: &SyntaxTrees,
        handle: ExpressionHandle,
        expected_subject: &mut Option<ExpressionHandle>,
        rightmost_end: &mut usize,
        out: &mut Vec<(
            ExpressionHandle,
            HandleSpan<syntax_trees::identifier::Identifier>,
            HandleSpan<syntax_trees::types::TypeReferenceHandle>,
        )>,
    ) -> bool {
        match syntax_trees.expressions.expression(handle) {
            ExpressionNode::Membership(membership_handle) => {
                let membership = syntax_trees.expressions.membership(*membership_handle);
                let subject = *expected_subject.get_or_insert(membership.value);
                if membership.value != subject {
                    return false;
                }
                *rightmost_end = syntax_trees.expressions.source_span(handle).span.end;
                out.push((
                    membership.value,
                    membership.domain,
                    membership.domain_arguments,
                ));
                true
            }
            ExpressionNode::Binary(binary)
                if binary.operator == BinaryOperator::And
                    && syntax_trees.expressions.source_span(handle).span.is_empty() =>
            {
                let left = binary.left;
                let right = binary.right;
                walk(syntax_trees, left, expected_subject, rightmost_end, out)
                    && walk(syntax_trees, right, expected_subject, rightmost_end, out)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    out.clear();
    let mut expected_subject = None;
    let mut rightmost_end = 0usize;
    walk(
        syntax_trees,
        root,
        &mut expected_subject,
        &mut rightmost_end,
        out,
    ) && !out.is_empty()
        && rightmost_end == fact_end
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
    let mut membership_leaves = Vec::new();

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
        let expression_span_end = fact_input.source_span_until(input).span.end;
        if collect_top_level_membership_conjunction(
            syntax_trees,
            value,
            expression_span_end,
            &mut membership_leaves,
        ) {
            for &(subject, domain_in_expressions, domain_arguments) in &membership_leaves {
                let mut domain = HandleSpan::empty();
                let members: Vec<_> = syntax_trees
                    .expressions
                    .identifier_path_members(domain_in_expressions)
                    .to_vec();
                for member in members {
                    let member_handle = syntax_trees.items.append_identifier_path_member(member);
                    domain.push_contiguous(member_handle);
                }
                let handle = syntax_trees.items.append_proof_fact(ProofFact::Membership(
                    ProofMembershipFact {
                        value: subject,
                        domain,
                        domain_arguments,
                    },
                ));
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
                let after_comma = input.take_punctuation(PunctuationKind::Comma, ",")?;
                if after_comma.at_punctuation(PunctuationKind::Equal) {
                    return Err(after_comma
                        .error_here("expected a proof fact after `,` before equation `=`"));
                }
                input = after_comma;
            }
            _ => {
                return Err(input.error_here("expected `;`, `,`, or end of proof facts"));
            }
        }
    }

    Ok((facts, input))
}
