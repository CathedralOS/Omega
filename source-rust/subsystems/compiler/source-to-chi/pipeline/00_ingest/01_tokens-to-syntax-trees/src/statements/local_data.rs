// Parses typed local declarations, `_ = call();` discard statements, retired
// `if` rejections, and iterative postorder copying of compound-assignment places.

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

// A member only needs its receiver. An indexed place also saves the copied
// collection while its index is being copied. Keep shallow paths inline.
#[derive(Clone, Copy, Default)]
struct TargetCopyFrame {
    original: ExpressionHandle,
    collection: ExpressionHandle, // Invalid until an `Indexed` frame has copied its collection and descends into its index.
}

#[derive(Default)]
struct TargetCopyStack {
    inline: [TargetCopyFrame; 8], // Fast path for shallow member/index chains without heap allocation.
    depth: usize,
    overflow: Vec<TargetCopyFrame>, // Holds frames beyond `inline.len()`.
}

impl TargetCopyStack {
    fn push(&mut self, frame: TargetCopyFrame) {
        if self.depth < self.inline.len() {
            self.inline[self.depth] = frame;
        } else {
            self.overflow.push(frame);
        }
        self.depth += 1;
    }

    fn pop(&mut self) -> Option<TargetCopyFrame> {
        self.depth = self.depth.checked_sub(1)?;
        if self.depth < self.inline.len() {
            Some(self.inline[self.depth])
        } else {
            self.overflow.pop()
        }
    }
}

/// Build the independent read side of a compound assignment in postorder.
/// An index may be a literal, plain name or member. A member's receiver
/// follows the ordinary place rules, even when the member is an index.
pub(crate) fn copy_compound_assignment_target(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
) -> ExpressionHandle {
    let expressions = &mut syntax_trees.expressions;
    let mut pending = TargetCopyStack::default();
    let mut current = expression;
    let mut copying_index = false;
    let original_count = expressions.expression_count();
    let copies = expressions.frontier();

    'descend: loop {
        // Reject cycles, dangling handles, and slots appended during this copy
        // (since `expressions.insert` grows the same arena we are reading from).
        if pending.depth >= original_count
            || copies.contains(current)
            || !expressions.contains_expression(current)
        {
            return ExpressionHandle::invalid();
        }
        let leaf = match expressions.expression(current) {
            ExpressionNode::Name {
                members,
                application: None,
            } => ExpressionNode::Name {
                members: *members,
                application: None,
            },
            ExpressionNode::Boolean(value) if copying_index => ExpressionNode::Boolean(*value),
            ExpressionNode::Integer(value) if copying_index => {
                ExpressionNode::Integer(value.clone())
            }
            ExpressionNode::Member(member_handle) => {
                let receiver = expressions.member(*member_handle).receiver;
                pending.push(TargetCopyFrame {
                    original: current,
                    ..Default::default()
                });
                current = receiver;
                copying_index = false;
                continue;
            }
            ExpressionNode::Indexed(indexed) if !copying_index => {
                pending.push(TargetCopyFrame {
                    original: current,
                    ..Default::default()
                });
                current = indexed.collection;
                continue;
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
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => return ExpressionHandle::invalid(),
        };
        let mut copied = expressions.insert(leaf);
        expressions.set_source_span(copied, expressions.source_span(current));

        while let Some(frame) = pending.pop() {
            let parent = match expressions.expression(frame.original) {
                ExpressionNode::Member(member_handle) => {
                    let member_copy = TableMemberExpression {
                        receiver: copied,
                        ..expressions.member(*member_handle).clone()
                    };
                    ExpressionNode::Member(expressions.insert_member(member_copy))
                }
                ExpressionNode::Indexed(indexed) if !frame.collection.is_valid() => {
                    pending.push(TargetCopyFrame {
                        collection: copied,
                        ..frame
                    });
                    current = indexed.index;
                    copying_index = true;
                    continue 'descend;
                }
                ExpressionNode::Indexed(_) => ExpressionNode::Indexed(TableIndexedExpression {
                    collection: frame.collection,
                    index: copied,
                }),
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
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {
                    unreachable!("only member and indexed places are pending")
                }
            };
            copied = expressions.insert(parent);
            expressions.set_source_span(copied, expressions.source_span(frame.original));
        }
        return copied;
    }
}

pub(crate) fn parse_local_data<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(TableLocalData, Input<'tokens, 'source>)>, crate::ParseError> {
    let declared_with_let = input.at_keyword(KeywordKind::Let);
    let input = if declared_with_let {
        input.after_raw_prefix(1)
    } else {
        input
    };
    parse_local_data_body(syntax_trees, input, declared_with_let)
}

pub(crate) fn parse_local_data_after_let<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    after_let: Input<'tokens, 'source>,
) -> Result<Option<(TableLocalData, Input<'tokens, 'source>)>, crate::ParseError> {
    parse_local_data_body(syntax_trees, after_let, true)
}

fn parse_local_data_body<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    declared_with_let: bool,
) -> Result<Option<(TableLocalData, Input<'tokens, 'source>)>, crate::ParseError> {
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
    let input = input.after_raw_prefix(1);
    let (type_reference, input) = parse_binding_type_reference(syntax_trees, input)?;
    let (initial_value, input) = if input.at_punctuation(PunctuationKind::Equal) {
        let input = input.after_raw_prefix(1);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend_fixture::Lexer;
    use crate::tests::{parse_error, parse_source};
    use source_text::SourceId;

    #[test]
    fn compound_assignment_accepts_members_of_places_as_stable_indices() {
        parse_source("machine update() { items[other[0].key] += 1; }");
        for target in ["items[compute()]", "items[other[0]]", "compute()"] {
            let error = parse_error(&format!("machine update() {{ {target} += 1; }}"));
            assert!(
                error
                    .message
                    .contains("compound assignment target must be a place"),
                "{error:?}"
            );
        }
    }

    #[test]
    fn compound_read_copies_source_spans_and_uses_distinct_handles() {
        let source_id = SourceId::default();
        let tokens = Lexer::new("items[other.key]").tokenize().unwrap();
        let mut trees = SyntaxTrees::new(source_id);
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, &mut trees);
        let (target, rest) = parse_expression_handle(&mut trees, input).unwrap();
        assert!(rest.is_empty());
        let read = copy_compound_assignment_target(&mut trees, target);
        let expressions = &trees.expressions;
        let ExpressionNode::Indexed(original) = expressions.expression(target) else {
            panic!()
        };
        let ExpressionNode::Indexed(copy) = expressions.expression(read) else {
            panic!()
        };
        let name_path = |handle| {
            let ExpressionNode::Name { members, .. } = expressions.expression(handle) else {
                panic!("expected collection name");
            };
            *members
        };
        assert_eq!(name_path(original.collection), name_path(copy.collection));
        for (before, after) in [
            (target, read),
            (original.collection, copy.collection),
            (original.index, copy.index),
        ] {
            assert_ne!(before, after);
            assert_ne!(expressions.source_span(before), Default::default());
            assert_eq!(
                expressions.source_span(before),
                expressions.source_span(after)
            );
        }
    }

    fn insert_name(trees: &mut SyntaxTrees) -> ExpressionHandle {
        trees.expressions.insert(ExpressionNode::Name {
            members: Default::default(),
            application: None,
        })
    }

    #[test]
    fn compound_read_rejects_default_and_dangling_handles() {
        for index in [
            ExpressionHandle::invalid(),
            ExpressionHandle::from_arena_index(3),
        ] {
            let mut trees = SyntaxTrees::new(SourceId::default());
            let collection = insert_name(&mut trees);
            let target =
                trees
                    .expressions
                    .insert(ExpressionNode::Indexed(TableIndexedExpression {
                        collection,
                        index,
                    }));
            assert!(
                !copy_compound_assignment_target(&mut trees, ExpressionHandle::invalid())
                    .is_valid()
            );
            assert!(!copy_compound_assignment_target(&mut trees, target).is_valid());
        }
    }

    #[test]
    fn compound_read_copies_deep_index_chains() {
        let mut trees = SyntaxTrees::new(SourceId::default());
        let base = insert_name(&mut trees);
        let index = trees.expressions.insert(ExpressionNode::Boolean(true));
        let mut target = base;
        for _ in 0..4096 {
            target = trees
                .expressions
                .insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection: target,
                    index,
                }));
        }
        let mut read = copy_compound_assignment_target(&mut trees, target);
        for _ in 0..4096 {
            let ExpressionNode::Indexed(copy) = trees.expressions.expression(read) else {
                panic!()
            };
            assert_ne!(copy.index, index);
            assert!(matches!(
                trees.expressions.expression(copy.index),
                ExpressionNode::Boolean(true)
            ));
            read = copy.collection;
        }
        assert_ne!(read, base);
        assert!(matches!(
            trees.expressions.expression(read),
            ExpressionNode::Name { .. }
        ));
    }
}
